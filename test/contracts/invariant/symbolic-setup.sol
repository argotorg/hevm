// SPDX-License-Identifier: MIT
pragma solidity ^0.8.19;

interface Prank {
    function prank(address) external;
}

contract Counter {
    uint256 public count;
    function increment() public { count++; }
}

contract ImmutableCounter is Counter {
    uint256 public immutable initialGas = gasleft();
}

contract ImmutableTargetTest {
    bool public constant IS_TEST = true;
    ImmutableCounter counter;

    function setUp() public {
        counter = new ImmutableCounter();
        new Counter();
    }

    function invariant_immutableCounter() public view { assert(counter.count() == 0); }
}

contract UnresolvedTargetTest {
    bool public constant IS_TEST = true;
    Counter counter;
    address unknown;
    address fromConstructor = deployUnknown();

    function setUp() public {
        counter = new Counter();
        Prank(address(uint160(uint256(keccak256("hevm cheat code"))))).prank(msg.sender);
        new Counter();
        unknown = deployUnknown();
    }

    function deployUnknown() private returns (address deployed) {
        // Deploy a single STOP. There is no Solidity artifact for this runtime.
        bytes memory init = hex"6001600c60003960016000f300";
        assembly { deployed := create(0, add(init, 32), mload(init)) }
    }

    function invariant_hold() public pure {}
    function invariant_knownCounter() public view { assert(counter.count() == 0); }
}

contract ExplicitTargetTest is UnresolvedTargetTest {
    function targetContracts() public view returns (address[] memory targets) {
        targets = new address[](1);
        targets[0] = address(counter);
    }
}

contract ExcludedTargetTest is UnresolvedTargetTest {
    function excludeContracts() public view returns (address[] memory targets) {
        targets = new address[](2);
        targets[0] = unknown;
        targets[1] = fromConstructor;
    }
}

contract SetupDepthTest {
    bool public constant IS_TEST = true;
    uint256 mark;

    function setUp() public {
        new Counter();
        if (msg.sender == address(0x1234)) mark = 1;
        else mark = 2;
    }

    function invariant_depth() public view {
        if (tx.origin == address(0x5678)) assert(mark <= 2);
        else assert(mark > 0);
    }
}
