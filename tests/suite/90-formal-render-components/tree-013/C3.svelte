<script>
	import { getAllContexts, getContext, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	console.log('got 1.0.0 0 ' + String(getContext('b')));
	console.log('keys 1.0.0 1 ' + [...getAllContexts().keys()].join(','));
	setContext('b', 1);
	$effect(() => {
		console.log('run 1.0.0 3');
		return () => console.log('teardown 1.0.0 3 ' + (document.getElementById('m1.0.0') !== null));
	});
	console.log('keys 1.0.0 4 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 1.0.0 5');
		return () => console.log('teardown 1.0.0 5 ' + (document.getElementById('m1.0.0') !== null));
	});
</script>

{#snippet sn1_0()}<C4 />{/snippet}
{#snippet sn1_1()}<C5 />{/snippet}
<i id="m1.0.0"></i>
{@render (st.s1 == null ? null : [sn1_0, sn1_1][st.s1])?.()}
