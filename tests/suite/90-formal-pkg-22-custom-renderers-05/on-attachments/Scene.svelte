<svelte:options customRenderer="./a.js" />
<script>
	import { state } from './state.svelte.js';
	let h = $derived(state.h);
	let v = $derived(state.v);
	let o = $derived(state.o);
	let f = $derived(state.f);
	let g = $derived(state.g);
</script>
<box onping={h} {@attach f} {@attach g}></box>{#if v}<box {...o} {@attach g}><leaf onping={h} {@attach f}></leaf></box>{/if}
