<svelte:options customRenderer="./a.js" />
<script>
	import { state } from './state.svelte.js';
	let h = $derived(state.h);
	let k = $derived(state.k);
	let o = $derived(state.o);
	let w = $derived(state.w);
</script>
<box {...o}></box><box onclick={h} onfoocapture={k} {...w}></box><svelte:element this={"dyn"} {...w} onkeydowncapture={h}></svelte:element>
