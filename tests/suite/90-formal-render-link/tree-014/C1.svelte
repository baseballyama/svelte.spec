<script>
	import { getAllContexts } from 'svelte';
	import { st } from './state.svelte.js';
	import C2 from './C2.svelte';
	import C4 from './C4.svelte';
	import C7 from './C7.svelte';
	$effect(() => {
		console.log('run 0 0');
		return () => console.log('teardown 0 0 ' + (document.getElementById('m0') !== null));
	});
	console.log('keys 0 1 ' + [...getAllContexts().keys()].join(','));
</script>

{#snippet sn0_0()}<C2 />{/snippet}
{#snippet sn0_1()}<C4 />{/snippet}
{#snippet sn0_2()}<C7 />{/snippet}
<i id="m0"></i>
{@render (st.s0 == null ? null : [sn0_0, sn0_1, sn0_2][st.s0])?.()}
