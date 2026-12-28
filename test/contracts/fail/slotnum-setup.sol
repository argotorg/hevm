// SPDX-License-Identifier: MIT
import {Test} from "forge-std/Test.sol";

contract SlotNumberTest is Test {
    uint256 setupSlot;

    function setUp() public {
        // SLOTNUM; MSTORE(0); RETURN(0, 32)
        address reader = address(0xbeef);
        vm.etch(reader, hex"4b5f5260205ff3");
        (bool ok, bytes memory data) = reader.staticcall("");
        require(ok);
        setupSlot = abi.decode(data, (uint256));
    }

    function prove_notSeven() public view {
        assert(setupSlot != 7);
    }
}
