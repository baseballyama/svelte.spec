<script>
	import { getAllContexts, getContext, hasContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C2 from './C2.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	import C8 from './C8.svelte';
	console.log('had 0.0 0 ' + hasContext('a'));
	console.log('keys 0.0 1 ' + [...getAllContexts().keys()].join(','));
	$effect.pre(() => {
		console.log('init 0.0 2');
	});
	console.log('got 0.0 3 ' + String(getContext('c')));
	const alts1 = [C2, C4, C5];
	let D1 = $derived(st.s1 == null ? null : alts1[st.s1]);
</script>

{#snippet sn2_0()}<C6 />{/snippet}
{#snippet sn2_1()}<C8 />{/snippet}
<i id="m0.0"></i>
<D1 />
{@render (st.s2 == null ? null : [sn2_0, sn2_1][st.s2])?.()}
