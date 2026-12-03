<script>
	import { setContext, getContext, hasContext, getAllContexts } from 'svelte';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	const show = (v) => (v === undefined ? 'undefined' : String(v));
	console.log('C0.0 keys ' + [...getAllContexts().keys()].join(','));
	console.log('C0.1 got ' + show(getContext('b')));
	console.log('C0.2 had ' + hasContext('b'));
</script>

{#snippet sn1_0()}<C2 />{/snippet}<C1 s0={sn1_0} />
