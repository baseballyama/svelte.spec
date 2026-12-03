<script>
	import { getContext, onDestroy, onMount } from 'svelte';
	onDestroy(() => console.log('teardown 0.1.1.0.1 0 ' + (document.getElementById('m0.1.1.0.1') !== null)));
	onMount(() => {
		console.log('run 0.1.1.0.1 1');
	});
	console.log('got 0.1.1.0.1 2 ' + String(getContext('b')));
	$effect(() => {
		console.log('run 0.1.1.0.1 3');
		return () => console.log('teardown 0.1.1.0.1 3 ' + (document.getElementById('m0.1.1.0.1') !== null));
	});
</script>

<i id="m0.1.1.0.1"></i>
