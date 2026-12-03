<script>
	import { setContext, getContext, hasContext, getAllContexts } from 'svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	let { s0 } = $props();
	const show = (v) => (v === undefined ? 'undefined' : String(v));
	setContext('b', 10);
	setContext('a', 8);
</script>

{@render s0()}
{#snippet sn3_0()}<C4 />{/snippet}{#snippet sn3_1()}<C5 />{/snippet}<C3 s0={sn3_0} s1={sn3_1} />
