<script>
	import { setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C5 from './C5.svelte';
	setContext('b', 8);
	$effect(() => {
		console.log('run 0.1.0 1');
		return () => console.log('teardown 0.1.0 1 ' + (document.getElementById('m0.1.0') !== null));
	});
</script>

<i id="m0.1.0"></i>
{#if st.s2 === 0}<C5 />{/if}
