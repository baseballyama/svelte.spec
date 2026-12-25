<svelte:options customRenderer="./a.js" />
<script>
	import { state } from './state.svelte.js';
	let v = $derived(state.v);
	let w = $derived(state.w);
	let c = $derived(state.c);
	let o = $derived(state.o);
</script>
<box a={v} style:x={w} class:y={c} {...o}></box>
