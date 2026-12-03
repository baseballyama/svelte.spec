<script>
	import { setContext, getContext, hasContext, getAllContexts } from 'svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	let { s0, s1 } = $props();
	const show = (v) => (v === undefined ? 'undefined' : String(v));
	setContext('a', 2);
	setContext('b', 7);
</script>

{@render s0()}
{#snippet sn4_0()}<C5 />{/snippet}{#snippet sn4_1()}<C6 />{@render s1()}{/snippet}<C4 s0={sn4_0} s1={sn4_1} />
