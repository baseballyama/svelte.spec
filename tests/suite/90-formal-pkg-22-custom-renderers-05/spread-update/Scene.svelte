<svelte:options customRenderer="./a.js" />
<script>
	import { state } from './state.svelte.js';
	let v = $derived(state.v);
	let o = $derived(state.o);
	let w = $derived(state.w);
</script>
<box {...o}></box><box {...o} a={v} {...w}></box>
