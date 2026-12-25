<svelte:options customRenderer="./a.js" />
<script>
	import Child from './Child.svelte';
	import Plain from './Plain.svelte';
	import { state } from './state.svelte.js';
	let v = $derived(state.v);
	let c = $derived(state.c);
	let o = $derived(state.o);
	let t = $derived(state.t);
</script>
<box></box><box class="k"></box><other class={c}></other><p-Q class={c} class:m={v}></p-Q><r class:m={v}></r><s1 a={v} class={c}></s1><t1 {...o}></t1><Child /><Plain /><svelte:element this={t} class={c}></svelte:element>
<style>box { x: y } .m { x: y } [a] { x: y } t1.z { x: y }</style>
