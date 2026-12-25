<svelte:options customRenderer="./renderer.js" />
<script>
	import { state } from './state.svelte.js';
	let v = $derived(state.v);
	let w = $derived(state.w);
</script>
<textarea value={v} rows="2">child {w}, {v} </textarea>
