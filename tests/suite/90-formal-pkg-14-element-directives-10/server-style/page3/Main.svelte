<svelte:options runes />
<script>
	import { note } from '../lib.js';
</script>

<div style:color={null} {...{ "style": "color: red; top: 1px" }} {...{ "style": "color: blue; left: 1px" }}></div><div style={"top: 1px"} {...{ "style": null }} style:color={"red"}></div><div style={"top: 1px"} {...{ "style": undefined }} style:color={null}></div><div {...{ "style": "top: 1px" }} style={note('last', "left: 2px; color: red !important")} style:color={"blue"}></div><div style={"top: 1px"} {...{ "id": "i" }} style:left={"3px"}></div><svelte:element this={"div"} style={"top: 1px"} {...{ "style": "left: 1px; color: red" }} style:color={""}></svelte:element>
