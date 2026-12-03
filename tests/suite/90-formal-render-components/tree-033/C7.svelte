<script>
	import { getAllContexts, onDestroy, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C8 from './C8.svelte';
	import C9 from './C9.svelte';
	setContext('c', 3);
	$effect(() => {
		console.log('run 1.1.0.0 1');
	});
	console.log('keys 1.1.0.0 2 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 1.1.0.0 3');
	});
	onMount(() => {
		console.log('run 1.1.0.0 4');
		return () => console.log('teardown 1.1.0.0 4 ' + (document.getElementById('m1.1.0.0') !== null));
	});
	onDestroy(() => console.log('teardown 1.1.0.0 5 ' + (document.getElementById('m1.1.0.0') !== null)));
</script>

{#snippet sn4_0()}<C8 />{/snippet}
{#snippet sn4_1()}<C9 />{/snippet}
<i id="m1.1.0.0"></i>
{@render (st.s4 == null ? null : [sn4_0, sn4_1][st.s4])?.()}
