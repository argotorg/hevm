// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

contract Codex {
    address public owner = msg.sender;
    bytes32[] public codex;

    constructor() { for (uint256 i = 0; i < 3; i++) codex.push(); }

    function revise(uint256 i, bytes32 v) external { codex[i] = v; }
}

// Only the bounds check keeps i small, it is not visible in the slot expression.
contract ArrayBoundedIndexPass {
    bool public constant IS_TEST = true;
    Codex c;

    function setUp() public { c = new Codex(); }

    function prove_owner_unchanged(uint256 i, bytes32 v) public {
        c.revise(i, v);
        assert(c.owner() == address(this));
    }
}
