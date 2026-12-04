<script>
	import { getAllContexts, getContext, onDestroy, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
	console.log('keys 0.0.1 0 ' + [...getAllContexts().keys()].join(','));
	console.log('got 0.0.1 1 ' + String(getContext('a')));
	console.log('got 0.0.1 2 ' + String(getContext('a')));
	onDestroy(() => console.log('teardown 0.0.1 3 ' + (document.getElementById('m0.0.1') !== null)));
	onMount(() => {
		console.log('run 0.0.1 4');
	});
</script>

{#snippet sn1_0()}<C5 />{/snippet}
{#snippet sn1_1()}<C6 />{/snippet}
{#snippet sn1_2()}<C7 />{/snippet}
<i id="m0.0.1"></i>
{@render (st.s1 == null ? null : [sn1_0, sn1_1, sn1_2][st.s1])?.()}
