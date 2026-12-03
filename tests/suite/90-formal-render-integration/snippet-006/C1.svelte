<script>
	import { setContext, getContext, hasContext, getAllContexts } from 'svelte';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
	let { s0, s1 } = $props();
	const show = (v) => (v === undefined ? 'undefined' : String(v));
	setContext('a', 14);
	console.log('C1.1 keys ' + [...getAllContexts().keys()].join(','));
	console.log('C1.2 had ' + hasContext('b'));
	console.log('C1.3 keys ' + [...getAllContexts().keys()].join(','));
</script>

{#snippet sn6_0()}<C7 />{/snippet}<C6 s0={sn6_0} />
{@render s1()}
