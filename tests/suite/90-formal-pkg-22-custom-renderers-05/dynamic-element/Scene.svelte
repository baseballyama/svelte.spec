<svelte:options customRenderer="./a.js" />
<script>
	import { state } from './state.svelte.js';
	let h = $derived(state.h);
	let k = $derived(state.k);
	let t = $derived(state.t);
</script>
<svelte:element this={t} onping={h} onpongcapture={k}><box onping={k}></box></svelte:element>
