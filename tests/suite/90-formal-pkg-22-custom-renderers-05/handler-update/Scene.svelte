<svelte:options customRenderer="./a.js" />
<script>
	import { state } from './state.svelte.js';
	let h = $derived(state.h);
	let k = $derived(state.k);
	let v = $derived(state.v);
	let o = $derived(state.o);
</script>
<box onping={h} onpingcapture={k} a={v}></box><box onping={v ? h : null} onpong={v && k}></box><box onping={o.x}></box>
