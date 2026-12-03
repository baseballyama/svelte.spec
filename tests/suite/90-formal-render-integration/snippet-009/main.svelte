<script>
	import { setContext, getContext, hasContext, getAllContexts } from 'svelte';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	const show = (v) => (v === undefined ? 'undefined' : String(v));
	setContext('b', 5);
	console.log('C0.1 got ' + show(getContext('b')));
	console.log('C0.2 keys ' + [...getAllContexts().keys()].join(','));
</script>

{#snippet sn1_0()}<C2 />{/snippet}{#snippet sn1_1()}{#snippet sn3_0()}<C4 />{/snippet}<C3 s0={sn3_0} />{/snippet}<C1 s0={sn1_0} s1={sn1_1} />
