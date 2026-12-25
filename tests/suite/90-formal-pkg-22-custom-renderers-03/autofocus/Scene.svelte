<svelte:options customRenderer="./renderer.js" />
<script>
	import { state } from './state.svelte.js';
	let v = $derived(state.v);
	let t = $derived(state.t);
	let o = $derived(state.o);
</script>
<box autofocus={v}></box><box {...o}></box><svelte:element this={t} autofocus={v}></svelte:element>
