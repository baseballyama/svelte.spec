<script>
	import { getContext, onDestroy, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C10 from './C10.svelte';
	import C11 from './C11.svelte';
	onMount(() => {
		console.log('run 0.0.1.1 0');
	});
	console.log('got 0.0.1.1 1 ' + String(getContext('b')));
	console.log('init 0.0.1.1 2');
	onMount(() => {
		console.log('run 0.0.1.1 3');
	});
	console.log('got 0.0.1.1 4 ' + String(getContext('b')));
	onDestroy(() => console.log('teardown 0.0.1.1 5 ' + (document.getElementById('m0.0.1.1') !== null)));
</script>

<i id="m0.0.1.1"></i>
{#if st.s3 === 0}<C10 />{/if}
{#if st.s4 === 0}<C11 />{/if}
