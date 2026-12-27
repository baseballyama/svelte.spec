<svelte:options runes />
<script>
	import { note } from '../lib.js';
</script>

<div style={"color: red; top: 1px; left: 2px !important"} style:color={"blue"} style:left={null}></div><div style={"COLOR: red; --X: 1; --x: 2"} style:color={null} style:--x={null}></div><div style={"/* a: b; */ color: red; top/* c */: 1px; --u: url(a;b:c); --s: \"x;y:'z\""} style:color={null} style:left|important={"3px"}></div><div style:color={"blue"} style={note('base', "color: red")}></div><div style={"color: red"} style:color={""}></div><div style={""} style:color={null}></div><div style={null} style:color={"red"}></div><svelte:element this={"div"} style={"color: red; top: 1px"} style:color={null}></svelte:element>
