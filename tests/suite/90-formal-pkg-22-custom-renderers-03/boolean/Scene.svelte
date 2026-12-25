<svelte:options customRenderer="./renderer.js" />
<script>
	import Child from './Child.svelte';
	import { state } from './state.svelte.js';
	let t = $derived(state.t);
	let o = $derived(state.o);
</script>
<box a disabled hidden autofocus muted></box><box {...o} a readonly></box><svelte:element this={t} a selected></svelte:element><Child p />
