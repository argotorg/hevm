// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

contract Codex {
    address public owner = msg.sender;
    bytes32[] public codex;

    // codex.length-- before Solidity 0.6
    function retract() external {
        assembly { sstore(codex.slot, sub(sload(codex.slot), 1)) }
    }

    function revise(uint256 i, bytes32 v) external { codex[i] = v; }
}

// Soundness guard: the length underflowed, so i = -keccak(1) overwrites owner.
contract ArrayUnboundedIndexFail {
    bool public constant IS_TEST = true;
    Codex c;

    function setUp() public {
        c = new Codex();
        c.retract();
    }

    function prove_owner_unchanged(uint256 i, bytes32 v) public {
        c.revise(i, v);
        assert(c.owner() == address(this));
    }
}
