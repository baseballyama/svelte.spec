<svelte:options customRenderer="./renderer.js" />
<script>
	import { state } from './state.svelte.js';
	let v = $derived(state.v);
	let w = $derived(state.w);
	let o = $derived(state.o);
	let xs = $derived(state.xs);
</script>
<box a={v} b={w} c="{v}" {...o}></box>{#each xs as x (x)}<i d={v} e={x} f={w}></i>{/each}<b g={v} h={w}></b>
