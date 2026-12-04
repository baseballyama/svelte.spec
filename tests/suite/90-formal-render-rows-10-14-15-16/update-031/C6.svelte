<script>
	import { getContext, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C7 from './C7.svelte';
	$effect.pre(() => {
		console.log('init 1.0.0.0 0');
	});
	onMount(() => {
		console.log('run 1.0.0.0 1');
	});
	console.log('got 1.0.0.0 2 ' + String(getContext('a')));
	$effect(() => {
		console.log('run 1.0.0.0 3');
		return () => console.log('teardown 1.0.0.0 3 ' + (document.getElementById('m1.0.0.0') !== null));
	});
</script>

<i id="m1.0.0.0"></i>
{#if st.s4 === 0}<C7 />{/if}
