<script>
	import { getContext, onDestroy, onMount } from 'svelte';
	console.log('got 0.0.0.0.0.2 0 ' + String(getContext('a')));
	$effect(() => {
		console.log('run 0.0.0.0.0.2 1');
	});
	onDestroy(() => console.log('teardown 0.0.0.0.0.2 2 ' + (document.getElementById('m0.0.0.0.0.2') !== null)));
	onMount(() => {
		console.log('run 0.0.0.0.0.2 3');
		return () => console.log('teardown 0.0.0.0.0.2 3 ' + (document.getElementById('m0.0.0.0.0.2') !== null));
	});
</script>

<i id="m0.0.0.0.0.2"></i>
