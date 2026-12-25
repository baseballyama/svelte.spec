<svelte:options customRenderer="./renderer.js" />
<script>
	import { state } from './state.svelte.js';
	let v = $derived(state.v);
</script>
<box a={v} b="{v}" disabled={v} hidden="{v}" defaultValue={v} autofocus={v} muted={v}></box>
