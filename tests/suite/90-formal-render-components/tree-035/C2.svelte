<script>
	import { getContext, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C3 from './C3.svelte';
	console.log('got 0.0.0.0 0 ' + String(getContext('c')));
	onMount(() => {
		console.log('run 0.0.0.0 1');
		return () => console.log('teardown 0.0.0.0 1 ' + (document.getElementById('m0.0.0.0') !== null));
	});
</script>

<i id="m0.0.0.0"></i>
{#if st.s2 === 0}<C3 />{/if}
