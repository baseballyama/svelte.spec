<script>
	import { getContext, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C2 from './C2.svelte';
	import C6 from './C6.svelte';
	console.log('got 0.0 0 ' + String(getContext('b')));
	console.log('got 0.0 1 ' + String(getContext('b')));
	onMount(() => {
		console.log('run 0.0 2');
	});
	onMount(() => {
		console.log('run 0.0 3');
		return () => console.log('teardown 0.0 3 ' + (document.getElementById('m0.0') !== null));
	});
	onMount(() => {
		console.log('run 0.0 4');
		return () => console.log('teardown 0.0 4 ' + (document.getElementById('m0.0') !== null));
	});
</script>

<i id="m0.0"></i>
{#if st.s1 === 0}<C2 />{/if}
<C6 />
