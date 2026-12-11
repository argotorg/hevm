// SPDX-License-Identifier: AGPL-3.0
pragma solidity ^0.8.0;

interface Inputs {
    function randomUint() external view returns (uint256);
    function randomUint(uint256 bits) external view returns (uint256);
    function randomUint(uint256 low, uint256 high) external view returns (uint256);
    function setArbitraryStorage(address account) external;
    function enableSymbolicStorage(address account) external;
    function store(address account, bytes32 slot, bytes32 value) external;
}

abstract contract CheatInputs {
    Inputs constant vm = Inputs(0x7109709ECfa91a80626fF3989D68f67F5b1DD12D);
}

contract Box is CheatInputs {
    uint256 public first = 5;
    uint256 public second = 7;
    mapping(address => uint256) public balances;
    function roll() public { first = vm.randomUint(8); }
}

contract SymbolicCheatInputs is CheatInputs {
    bool public constant IS_TEST = true;
    Box box;
    Box worker;
    uint256 immutable choice;

    constructor() { choice = vm.randomUint(10, 20); }
    function setUp() public {
        worker = new Box();
        box = new Box();
        vm.setArbitraryStorage(address(box));
    }

    function targetContracts() public view returns (address[] memory targets) {
        targets = new address[](1);
        targets[0] = address(worker);
    }

    function invariant_prefixReplay() public view {
        assert(choice != 20 || box.first() == 0 || worker.first() != 255);
    }

    function prove_setupReplay(address who) public view {
        (bool ok,) = address(vm).staticcall(abi.encodeWithSignature("randomUint(uint256,uint256)", 2, 1));
        require(!ok);
        assert(choice != 20 || box.balances(who) == 0);
    }

    function prove_fresh() public view { assert(vm.randomUint() == vm.randomUint(256)); }

    function prove_slotReplay() public {
        Box other = new Box();
        vm.store(address(other), bytes32(0), bytes32(vm.randomUint(8)));
        assert(other.second() == 7);
        assert(other.first() != 255);
    }

    function prove_bounds(uint256 low, uint256 high) public view {
        if (low <= high) {
            uint256 x = vm.randomUint(low, high);
            assert(low <= x && x <= high);
        } else {
            (bool ok,) = address(vm).staticcall(abi.encodeWithSignature("randomUint(uint256,uint256)", low, high));
            assert(!ok);
        }
        (bool validWidth,) = address(vm).staticcall(abi.encodeWithSignature("randomUint(uint256)", 257));
        assert(!validWidth);
        assert(vm.randomUint(0) == 0);
        assert(vm.randomUint(3, 3) == 3);
    }

    function prove_writeAndRepeat(uint256 value) public {
        Box other = new Box();
        uint256 before = box.first();
        vm.enableSymbolicStorage(address(other));
        vm.store(address(other), bytes32(0), bytes32(value));
        assert(other.first() == value);
        assert(box.first() == before);
        vm.store(address(worker), bytes32(0), bytes32(vm.randomUint(0, 100)));
        assert(worker.first() <= 100 && worker.second() == 7);
        (bool ok,) = address(vm).call(abi.encodeCall(vm.setArbitraryStorage, (address(other))));
        assert(!ok);
    }
}
