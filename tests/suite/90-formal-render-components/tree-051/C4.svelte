<script>
	import { getAllContexts, onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
	console.log('keys 0.0.1.0 0 ' + [...getAllContexts().keys()].join(','));
	$effect(() => {
		console.log('run 0.0.1.0 1');
	});
	onDestroy(() => console.log('teardown 0.0.1.0 2 ' + (document.getElementById('m0.0.1.0') !== null)));
</script>

{#snippet sn2_0()}<C6 />{/snippet}
{#snippet sn2_1()}<C7 />{/snippet}
{#snippet sn2_2()}<C8 />{/snippet}
<i id="m0.0.1.0"></i>
<C5 />
{@render (st.s2 == null ? null : [sn2_0, sn2_1, sn2_2][st.s2])?.()}
