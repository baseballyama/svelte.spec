<script>
	import { getAllContexts, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C3 from './C3.svelte';
	onMount(() => {
		console.log('run 0.0.0 0');
		return () => console.log('teardown 0.0.0 0 ' + (document.getElementById('m0.0.0') !== null));
	});
	console.log('keys 0.0.0 1 ' + [...getAllContexts().keys()].join(','));
	$effect(() => {
		console.log('run 0.0.0 2');
		return () => console.log('teardown 0.0.0 2 ' + (document.getElementById('m0.0.0') !== null));
	});
</script>

<i id="m0.0.0"></i>
{#if st.s1 === 0}<C3 />{/if}
