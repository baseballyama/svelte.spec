<script>
	import { onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C5 from './C5.svelte';
	$effect.pre(() => {
		console.log('init 0.0.0.1 0');
	});
	onDestroy(() => console.log('teardown 0.0.0.1 1 ' + (document.getElementById('m0.0.0.1') !== null)));
	$effect(() => {
		console.log('run 0.0.0.1 2');
		return () => console.log('teardown 0.0.0.1 2 ' + (document.getElementById('m0.0.0.1') !== null));
	});
	$effect(() => {
		console.log('run 0.0.0.1 3');
		return () => console.log('teardown 0.0.0.1 3 ' + (document.getElementById('m0.0.0.1') !== null));
	});
</script>

<i id="m0.0.0.1"></i>
{#if st.s2 === 0}<C5 />{/if}
