<svelte:options customRenderer="./b.js" />
<script>
	import { state } from './state.svelte.js';
	let h = $derived(state.h);
	let v = $derived(state.v);
	let o = $derived(state.o);
	let f = $derived(state.f);
</script>
<box onclick={h}></box>{#if v}<box {...o} {@attach f}></box>{/if}
