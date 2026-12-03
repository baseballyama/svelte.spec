<script>
	import { getContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C6 from './C6.svelte';
	console.log('got 0.1 0 ' + String(getContext('a')));
	$effect(() => {
		console.log('run 0.1 1');
		return () => console.log('teardown 0.1 1 ' + (document.getElementById('m0.1') !== null));
	});
</script>

<i id="m0.1"></i>
{#if st.s2 === 0}<C6 />{/if}
