<script>
	import { setContext, getContext, hasContext, getAllContexts } from 'svelte';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	const show = (v) => (v === undefined ? 'undefined' : String(v));
	console.log('C0.0 got ' + show(getContext('b')));
	setContext('a', 4);
	setContext('b', 1);
</script>

{#snippet sn1_0()}{#snippet sn2_0()}<C3 />{/snippet}<C2 s0={sn2_0} />{/snippet}{#snippet sn1_1()}<C4 />{/snippet}<C1 s0={sn1_0} s1={sn1_1} />
