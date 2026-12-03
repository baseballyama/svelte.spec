<script>
	import { getAllContexts, getContext, onDestroy, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C2 from './C2.svelte';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
	$effect.pre(() => {
		console.log('init 0.0 0');
	});
	onDestroy(() => console.log('teardown 0.0 1 ' + (document.getElementById('m0.0') !== null)));
	setContext('b', 2);
	console.log('got 0.0 3 ' + String(getContext('b')));
	console.log('keys 0.0 4 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 0.0 5');
		return () => console.log('teardown 0.0 5 ' + (document.getElementById('m0.0') !== null));
	});
</script>

{#snippet sn1_0()}<C2 />{/snippet}
{#snippet sn1_1()}<C7 />{/snippet}
{#snippet sn1_2()}<C8 />{/snippet}
<i id="m0.0"></i>
{@render (st.s1 == null ? null : [sn1_0, sn1_1, sn1_2][st.s1])?.()}
