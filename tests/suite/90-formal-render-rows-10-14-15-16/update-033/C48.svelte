<script>
	import { getContext, onDestroy, onMount } from 'svelte';
	onDestroy(() => console.log('teardown 1.2.0.0 0 ' + (document.getElementById('m1.2.0.0') !== null)));
	console.log('got 1.2.0.0 1 ' + String(getContext('c')));
	onMount(() => {
		console.log('run 1.2.0.0 2');
	});
	$effect(() => {
		console.log('run 1.2.0.0 3');
		return () => console.log('teardown 1.2.0.0 3 ' + (document.getElementById('m1.2.0.0') !== null));
	});
</script>

<i id="m1.2.0.0"></i>
