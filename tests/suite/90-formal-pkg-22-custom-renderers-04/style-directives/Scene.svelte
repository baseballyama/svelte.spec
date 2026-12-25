<svelte:options customRenderer="./a.js" />
<script>
	import { state } from './state.svelte.js';
	let v = $derived(state.v);
	let w = $derived(state.w);
	let s = $derived(state.s);
	let o = $derived(state.o);
</script>
<box style="Color: red; b: c !important" style:color={v} style:b|important={w} style:--Cc={v}></box><box style:x={v} style:Yy={w}></box><box style={s} style:color={v}></box><box style:v style:p="a{w}b" style:q="lit"></box><box {...o} style:color={v}></box><svelte:element this={"dyn"} style={s} style:x={v}></svelte:element>
