<svelte:options customRenderer="./a.js" />
<script>
	import { state } from './state.svelte.js';
	let v = $derived(state.v);
	let w = $derived(state.w);
	let s = $derived(state.s);
	let o = $derived(state.o);
</script>
<box style={s}></box><box style="--a: {v}; b: {w}"></box><box {...o}></box><svelte:element this={"dyn"} style={s}></svelte:element>
