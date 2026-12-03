<script>
	import { onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C3 from './C3.svelte';
	setContext('b', 6);
	setContext('c', 3);
	onMount(() => {
		console.log('run 1.0 2');
		return () => console.log('teardown 1.0 2 ' + (document.getElementById('m1.0') !== null));
	});
	onMount(() => {
		console.log('run 1.0 3');
	});
</script>

<i id="m1.0"></i>
{#if st.s1 === 0}<C3 />{/if}
