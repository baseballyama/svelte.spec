<svelte:options customRenderer="./renderer.js" />
<script>
	import { state } from './state.svelte.js';
	let v = $derived(state.v);
	let w = $derived(state.w);
</script>
<box><textarea rows="2">{v}</textarea><textarea>{w}</textarea></box>
