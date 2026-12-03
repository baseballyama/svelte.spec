<script>
	import { setContext, getContext, hasContext, getAllContexts } from 'svelte';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	const show = (v) => (v === undefined ? 'undefined' : String(v));
	setContext('a', 3);
	console.log('C0.1 got ' + show(getContext('a')));
</script>

{#snippet sn1_0()}<C2 />{/snippet}{#snippet sn1_1()}<C3 />{/snippet}<C1 s0={sn1_0} s1={sn1_1} />
