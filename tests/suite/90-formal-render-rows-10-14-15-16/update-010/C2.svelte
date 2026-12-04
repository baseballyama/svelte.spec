<script>
	import { onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C3 from './C3.svelte';
	onDestroy(() => console.log('teardown 0.0.0 0 ' + (document.getElementById('m0.0.0') !== null)));
	$effect.pre(() => {
		console.log('init 0.0.0 1');
	});
	$effect.pre(() => {
		console.log('init 0.0.0 2');
	});
</script>

<i id="m0.0.0"></i>
{#if st.s1 === 0}<C3 />{/if}
