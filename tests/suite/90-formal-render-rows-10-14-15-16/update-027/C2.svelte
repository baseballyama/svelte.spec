<script>
	import { onDestroy, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	setContext('c', 8);
	onMount(() => {
		console.log('run 0.0.0.0 1');
		return () => console.log('teardown 0.0.0.0 1 ' + (document.getElementById('m0.0.0.0') !== null));
	});
	onDestroy(() => console.log('teardown 0.0.0.0 2 ' + (document.getElementById('m0.0.0.0') !== null)));
	$effect(() => {
		console.log('run 0.0.0.0 3');
		return () => console.log('teardown 0.0.0.0 3 ' + (document.getElementById('m0.0.0.0') !== null));
	});
</script>

<i id="m0.0.0.0"></i>
{#if st.s2 === 0}<C3 />{/if}
<C4 />
