<svelte:options customRenderer="./a.js" />
<script>
	import { state } from './state.svelte.js';
	let h = $derived(state.h);
	let o = $derived(state.o);
	let w = $derived(state.w);
</script>
<box onping={h} {...o}></box><box {...o} onping={h}></box><box {...o} onping={h} {...w}></box><box onping={h}></box>
