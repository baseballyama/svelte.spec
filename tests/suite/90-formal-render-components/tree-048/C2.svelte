<script>
	import { getContext, hasContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C3 from './C3.svelte';
	console.log('got 0.0.0.0 0 ' + String(getContext('a')));
	console.log('got 0.0.0.0 1 ' + String(getContext('a')));
	console.log('had 0.0.0.0 2 ' + hasContext('c'));
	$effect(() => {
		console.log('run 0.0.0.0 3');
		return () => console.log('teardown 0.0.0.0 3 ' + (document.getElementById('m0.0.0.0') !== null));
	});
</script>

<i id="m0.0.0.0"></i>
{#if st.s2 === 0}<C3 />{/if}
