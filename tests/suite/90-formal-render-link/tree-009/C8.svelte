<script>
	import { getContext, onDestroy, onMount } from 'svelte';
	console.log('got 1.0.0.2 0 ' + String(getContext('c')));
	onMount(() => {
		console.log('run 1.0.0.2 1');
	});
	onDestroy(() => console.log('teardown 1.0.0.2 2 ' + (document.getElementById('m1.0.0.2') !== null)));
	$effect(() => {
		console.log('run 1.0.0.2 3');
		return () => console.log('teardown 1.0.0.2 3 ' + (document.getElementById('m1.0.0.2') !== null));
	});
</script>

<i id="m1.0.0.2"></i>
