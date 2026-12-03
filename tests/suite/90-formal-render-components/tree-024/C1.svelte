<script>
	import { onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C2 from './C2.svelte';
	onDestroy(() => console.log('teardown 0 0 ' + (document.getElementById('m0') !== null)));
	$effect(() => {
		console.log('run 0 1');
	});
	$effect(() => {
		console.log('run 0 2');
	});
</script>

<i id="m0"></i>
{#if st.s0 === 0}<C2 />{/if}
