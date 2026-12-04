<script>
	import { hasContext, onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C17 from './C17.svelte';
	$effect(() => {
		console.log('run 2.0 0');
	});
	$effect(() => {
		console.log('run 2.0 1');
		return () => console.log('teardown 2.0 1 ' + (document.getElementById('m2.0') !== null));
	});
	console.log('had 2.0 2 ' + hasContext('c'));
	console.log('had 2.0 3 ' + hasContext('c'));
	onDestroy(() => console.log('teardown 2.0 4 ' + (document.getElementById('m2.0') !== null)));
</script>

<i id="m2.0"></i>
{#if st.s5 === 0}<C17 />{/if}
