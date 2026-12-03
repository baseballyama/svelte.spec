<script>
	import { setContext, getContext, hasContext, getAllContexts } from 'svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	let { s0, s1 } = $props();
	const show = (v) => (v === undefined ? 'undefined' : String(v));
	setContext('b', 12);
	setContext('a', 9);
	setContext('a', 1);
</script>

{@render s1()}
{@render s0()}
{#snippet sn4_0()}<C5 />{/snippet}<C4 s0={sn4_0} />
