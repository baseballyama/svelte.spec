<script>
	import { setContext, getContext, hasContext, getAllContexts } from 'svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	let { s0 } = $props();
	const show = (v) => (v === undefined ? 'undefined' : String(v));
	setContext('b', 12);
	setContext('b', 9);
	setContext('a', 7);
</script>

{#snippet sn3_0()}<C4 />{/snippet}<C3 s0={sn3_0} />
{@render s0()}
