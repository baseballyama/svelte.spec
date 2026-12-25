<svelte:options customRenderer="./a.js" />
<script>
	import { state } from './state.svelte.js';
	let v = $derived(state.v);
	let w = $derived(state.w);
	let c = $derived(state.c);
	let o = $derived(state.o);
</script>
<box class={c} class:x={v} class:y={w}></box><box class:x={v} class:y={w}></box><box class="x a" class:x={v}></box><box {...o} class:x={v}></box><box class={c} {...o} class:x={w}></box><svelte:element this={"dyn"} class={c} class:x={v}></svelte:element>
