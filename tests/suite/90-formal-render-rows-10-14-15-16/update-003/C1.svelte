<script>
	import { onDestroy, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C2 from './C2.svelte';
	onMount(() => {
		console.log('run 0.0 0');
		return () => console.log('teardown 0.0 0 ' + (document.getElementById('m0.0') !== null));
	});
	setContext('b', 2);
	onDestroy(() => console.log('teardown 0.0 2 ' + (document.getElementById('m0.0') !== null)));
</script>

<i id="m0.0"></i>
{#if st.s1 === 0}<C2 />{/if}
