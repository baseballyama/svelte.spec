<svelte:options customRenderer="./renderer.js" />
<script>
	import Child from './Child.svelte';
	import { state } from './state.svelte.js';
	let v = $derived(state.v);
	let t = $derived(state.t);
</script>
<!--note 1--><box><!--note 2-->a <!--note 3--> b</box><i><!--note 4--></i>{#if v}<!--note 5--><b></b>{:else}<!--note 6--><!--note 6-->{/if}<Child><!--note 7-->{v}</Child><svelte:element this={t}><!--note--><!--note 8--></svelte:element>
