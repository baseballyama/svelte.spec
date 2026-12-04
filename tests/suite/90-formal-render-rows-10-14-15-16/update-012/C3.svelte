<script>
	import { getContext, onDestroy, onMount } from 'svelte';
	onMount(() => {
		console.log('run 0.0.0.0.0.0 0');
	});
	onDestroy(() => console.log('teardown 0.0.0.0.0.0 1 ' + (document.getElementById('m0.0.0.0.0.0') !== null)));
	$effect(() => {
		console.log('run 0.0.0.0.0.0 2');
		return () => console.log('teardown 0.0.0.0.0.0 2 ' + (document.getElementById('m0.0.0.0.0.0') !== null));
	});
	console.log('got 0.0.0.0.0.0 3 ' + String(getContext('a')));
	$effect(() => {
		console.log('run 0.0.0.0.0.0 4');
		return () => console.log('teardown 0.0.0.0.0.0 4 ' + (document.getElementById('m0.0.0.0.0.0') !== null));
	});
</script>

<i id="m0.0.0.0.0.0"></i>
