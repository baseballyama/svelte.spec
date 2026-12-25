<svelte:options customRenderer="./renderer.js" />
<script>
	import { state } from './state.svelte.js';
	let v = $derived(state.v);
	let t = $derived(state.t);
</script>
<svelte:element this="my-Box" a={v}>{v}</svelte:element><svelte:element this="{'Lit'}"></svelte:element><svelte:element this="Outer"><svelte:element this={t} a={v}><svelte:element this="Inner">{v}</svelte:element></svelte:element></svelte:element>
