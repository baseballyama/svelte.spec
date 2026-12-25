<svelte:options customRenderer="./renderer.js" />
<script>
	import Child from './Child.svelte';
	import { state } from './state.svelte.js';
	let v = $derived(state.v);
</script>
<scrollView><my-Item></my-Item><ns:item-One><linearGradient /></ns:item-One></scrollView><template><item a={v}>{v}</item></template><select><option>x</option><selectedcontent></selectedcontent></select><svg><foreignObject><DIV-x /></foreignObject></svg><table>{#if v}<tr><P-q></P-q></tr>{/if}</table><noScript a={v}>{v}</noScript><input /><Child />
