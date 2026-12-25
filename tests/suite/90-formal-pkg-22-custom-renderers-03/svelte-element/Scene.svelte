<svelte:options customRenderer="./renderer.js" />
<script>
	import { state } from './state.svelte.js';
	let v = $derived(state.v);
	let t = $derived(state.t);
</script>
<svelte:element this={t} a={v}>{v}<i b={v}></i></svelte:element>
