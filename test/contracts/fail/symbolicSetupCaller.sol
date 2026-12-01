// SPDX-License-Identifier: AGPL-3.0
pragma solidity >=0.8.0 <0.9.0;

contract SymbolicSetupCaller {
    bool public constant IS_TEST = true;
    address private immutable deployer;
    address private setupOrigin;
    address private setupCoinbase;
    uint256 private choice;
    event Seen(address who);

    constructor() {
        deployer = msg.sender;
    }

    function setUp() public {
        emit Seen(msg.sender);
        setupOrigin = tx.origin;
        setupCoinbase = block.coinbase;
        if (msg.sender == address(0x1234)) choice = 1;
        else choice = 2;
    }

    function prove_context() public view {
        assert(deployer == msg.sender);
        assert(setupOrigin == tx.origin);
        assert(setupCoinbase == block.coinbase);
        assert(choice == (msg.sender == address(0x1234) ? 1 : 2));
    }

    function prove_neverOne() public view { assert(choice != 1); }
    function prove_neverTwo() public view { assert(choice != 2); }
}

contract SometimesRevertsInSetup {
    bool public constant IS_TEST = true;

    function setUp() public view { require(msg.sender != address(0x1234)); }
    function prove_survivingBranch() public pure {}
}
