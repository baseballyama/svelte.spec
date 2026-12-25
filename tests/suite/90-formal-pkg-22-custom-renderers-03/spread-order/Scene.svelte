<svelte:options customRenderer="./renderer.js" />
<script>
	import { state } from './state.svelte.js';
	let v = $derived(state.v);
	let w = $derived(state.w);
	let o = $derived(state.o);
</script>
<box a={v} {...o} b={w}></box><box {...o} a={v} {...w}></box>
