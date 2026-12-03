<script>
	import { hasContext, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C13 from './C13.svelte';
	$effect(() => {
		console.log('run 0.1.1.0 0');
	});
	onMount(() => {
		console.log('run 0.1.1.0 1');
	});
	console.log('had 0.1.1.0 2 ' + hasContext('c'));
	setContext('b', 3);
	onMount(() => {
		console.log('run 0.1.1.0 4');
		return () => console.log('teardown 0.1.1.0 4 ' + (document.getElementById('m0.1.1.0') !== null));
	});
	$effect(() => {
		console.log('run 0.1.1.0 5');
		return () => console.log('teardown 0.1.1.0 5 ' + (document.getElementById('m0.1.1.0') !== null));
	});
</script>

<i id="m0.1.1.0"></i>
{#if st.s7 === 0}<C13 />{/if}
