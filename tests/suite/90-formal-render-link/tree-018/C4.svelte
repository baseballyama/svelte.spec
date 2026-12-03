<script>
	import { getContext, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C5 from './C5.svelte';
	console.log('got 1.0.0.0 0 ' + String(getContext('a')));
	setContext('c', 7);
	$effect.pre(() => {
		console.log('init 1.0.0.0 2');
	});
	console.log('got 1.0.0.0 3 ' + String(getContext('b')));
	onMount(() => {
		console.log('run 1.0.0.0 4');
		return () => console.log('teardown 1.0.0.0 4 ' + (document.getElementById('m1.0.0.0') !== null));
	});
</script>

<i id="m1.0.0.0"></i>
{#if st.s3 === 0}<C5 />{/if}
