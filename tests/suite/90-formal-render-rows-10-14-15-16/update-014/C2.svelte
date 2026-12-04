<script>
	import { getContext, onDestroy, onMount } from 'svelte';
	import C3 from './C3.svelte';
	console.log('got 0.0.0.0 0 ' + String(getContext('a')));
	onMount(() => {
		console.log('run 0.0.0.0 1');
	});
	onMount(() => {
		console.log('run 0.0.0.0 2');
		return () => console.log('teardown 0.0.0.0 2 ' + (document.getElementById('m0.0.0.0') !== null));
	});
	onDestroy(() => console.log('teardown 0.0.0.0 3 ' + (document.getElementById('m0.0.0.0') !== null)));
	$effect(() => {
		console.log('run 0.0.0.0 4');
	});
	onDestroy(() => console.log('teardown 0.0.0.0 5 ' + (document.getElementById('m0.0.0.0') !== null)));
</script>

<i id="m0.0.0.0"></i>
<C3 />
