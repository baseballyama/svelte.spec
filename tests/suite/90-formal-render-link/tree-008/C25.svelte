<script>
	import { getAllContexts, onDestroy, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C26 from './C26.svelte';
	import C27 from './C27.svelte';
	import C28 from './C28.svelte';
	import C29 from './C29.svelte';
	$effect.pre(() => {
		console.log('init 2.0.1.1 0');
	});
	onDestroy(() => console.log('teardown 2.0.1.1 1 ' + (document.getElementById('m2.0.1.1') !== null)));
	onDestroy(() => console.log('teardown 2.0.1.1 2 ' + (document.getElementById('m2.0.1.1') !== null)));
	onMount(() => {
		console.log('run 2.0.1.1 3');
	});
	console.log('keys 2.0.1.1 4 ' + [...getAllContexts().keys()].join(','));
	onDestroy(() => console.log('teardown 2.0.1.1 5 ' + (document.getElementById('m2.0.1.1') !== null)));
</script>

{#snippet sn11_0()}<C27 />{/snippet}
{#snippet sn11_1()}<C28 />{/snippet}
{#snippet sn11_2()}<C29 />{/snippet}
<i id="m2.0.1.1"></i>
{#if st.s10 === 0}<C26 />{/if}
{@render (st.s11 == null ? null : [sn11_0, sn11_1, sn11_2][st.s11])?.()}
