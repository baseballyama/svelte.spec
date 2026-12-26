<svelte:options customRenderer="./a.js" />
<script>
	import Other from './Other.svelte';
	import Dom from './Dom.svelte';
	import { state } from './state.svelte.js';
	let h = $derived(state.h);
	let k = $derived(state.k);
	let v = $derived(state.v);
	let o = $derived(state.o);
	let f = $derived(state.f);
</script>
<box onping={h}></box><Other p={h} q={o}><b onping={h} {@attach f}></b></Other><Dom p={k}><b {...o}></b></Dom>{#if v}<Other p={k} />{/if}
