<script>
	import { onDestroy, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C22 from './C22.svelte';
	onDestroy(() => console.log('teardown 2.0 0 ' + (document.getElementById('m2.0') !== null)));
	console.log('init 2.0 1');
	onMount(() => {
		console.log('run 2.0 2');
		return () => console.log('teardown 2.0 2 ' + (document.getElementById('m2.0') !== null));
	});
</script>

<i id="m2.0"></i>
{#if st.s7 === 0}<C22 />{/if}
