<script>
	import { getContext, onDestroy, onMount } from 'svelte';
	$effect(() => {
		console.log('run 0.0.1.0.2 0');
	});
	onDestroy(() => console.log('teardown 0.0.1.0.2 1 ' + (document.getElementById('m0.0.1.0.2') !== null)));
	console.log('got 0.0.1.0.2 2 ' + String(getContext('c')));
	$effect(() => {
		console.log('run 0.0.1.0.2 3');
	});
	onMount(() => {
		console.log('run 0.0.1.0.2 4');
		return () => console.log('teardown 0.0.1.0.2 4 ' + (document.getElementById('m0.0.1.0.2') !== null));
	});
</script>

<i id="m0.0.1.0.2"></i>
