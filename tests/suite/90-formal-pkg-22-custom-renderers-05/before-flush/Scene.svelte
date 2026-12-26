<svelte:options customRenderer="./a.js" />
<script>
	import Child from './Child.svelte';
	import { state } from './state.svelte.js';
	let h = $derived(state.h);
	let k = $derived(state.k);
	let v = $derived(state.v);
	let o = $derived(state.o);
</script>
<box onping={h} onpongcapture={v ? k : null}><leaf onping={o.x}></leaf></box><Child p={h} />
