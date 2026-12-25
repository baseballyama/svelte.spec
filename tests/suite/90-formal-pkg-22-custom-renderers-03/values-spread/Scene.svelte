<svelte:options customRenderer="./renderer.js" />
<script>
	import { state } from './state.svelte.js';
	let v = $derived(state.v);
	let t = $derived(state.t);
	let o = $derived(state.o);
</script>
<box {...o} a={v}></box><svelte:element this={t} b={v} c="{v}" {...o}></svelte:element>
