<script>
	import { getAllContexts, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
	console.log('keys 0.0.0.0 0 ' + [...getAllContexts().keys()].join(','));
	setContext('b', 7);
	setContext('c', 6);
	const alts2 = [C3, C4, C5];
	let D2 = $derived(st.s2 == null ? null : alts2[st.s2]);
</script>

{#snippet sn3_0()}<C6 />{/snippet}
{#snippet sn3_1()}<C7 />{/snippet}
<i id="m0.0.0.0"></i>
<D2 />
{@render (st.s3 == null ? null : [sn3_0, sn3_1][st.s3])?.()}
