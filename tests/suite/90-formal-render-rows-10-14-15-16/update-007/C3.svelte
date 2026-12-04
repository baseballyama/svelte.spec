<script>
	import { hasContext, onDestroy, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C4 from './C4.svelte';
	$effect(() => {
		console.log('run 0.1.0.0 0');
	});
	onMount(() => {
		console.log('run 0.1.0.0 1');
		return () => console.log('teardown 0.1.0.0 1 ' + (document.getElementById('m0.1.0.0') !== null));
	});
	console.log('had 0.1.0.0 2 ' + hasContext('c'));
	onDestroy(() => console.log('teardown 0.1.0.0 3 ' + (document.getElementById('m0.1.0.0') !== null)));
	$effect(() => {
		console.log('run 0.1.0.0 4');
		return () => console.log('teardown 0.1.0.0 4 ' + (document.getElementById('m0.1.0.0') !== null));
	});
</script>

<i id="m0.1.0.0"></i>
{#if st.s2 === 0}<C4 />{/if}
