<script>
	import { getAllContexts, getContext, onDestroy, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C3 from './C3.svelte';
	onDestroy(() => console.log('teardown 1.0 0 ' + (document.getElementById('m1.0') !== null)));
	onMount(() => {
		console.log('run 1.0 1');
	});
	console.log('keys 1.0 2 ' + [...getAllContexts().keys()].join(','));
	console.log('init 1.0 3');
	console.log('got 1.0 4 ' + String(getContext('a')));
</script>

<i id="m1.0"></i>
{#if st.s1 === 0}<C3 />{/if}
