<svelte:options customRenderer="./renderer.js" />
<script>
	import { state } from './state.svelte.js';
	let v = $derived(state.v);
	let w = $derived(state.w);
</script>
<textarea value="a">
b</textarea><textarea>

 c</textarea><textarea value={v}>{w}
 d</textarea>
