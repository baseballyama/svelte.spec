<script>
	import { getAllContexts, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C6 from './C6.svelte';
	import C9 from './C9.svelte';
	setContext('b', 2);
	console.log('keys 0.0 1 ' + [...getAllContexts().keys()].join(','));
	$effect(() => {
		console.log('run 0.0 2');
	});
	setContext('b', 6);
	$effect(() => {
		console.log('run 0.0 4');
	});
</script>

{#snippet sn2_0()}<C3 />{/snippet}
{#snippet sn2_1()}<C6 />{/snippet}
{#snippet sn2_2()}<C9 />{/snippet}
<i id="m0.0"></i>
{#if st.s1 === 0}<C2 />{/if}
{@render (st.s2 == null ? null : [sn2_0, sn2_1, sn2_2][st.s2])?.()}
