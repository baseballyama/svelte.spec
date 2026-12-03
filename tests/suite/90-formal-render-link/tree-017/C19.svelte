<script>
	import { getContext, onDestroy, onMount } from 'svelte';
	onDestroy(() => console.log('teardown 1.0.0.0 0 ' + (document.getElementById('m1.0.0.0') !== null)));
	console.log('got 1.0.0.0 1 ' + String(getContext('a')));
	console.log('init 1.0.0.0 2');
	$effect(() => {
		console.log('run 1.0.0.0 3');
		return () => console.log('teardown 1.0.0.0 3 ' + (document.getElementById('m1.0.0.0') !== null));
	});
	onMount(() => {
		console.log('run 1.0.0.0 4');
	});
	$effect(() => {
		console.log('run 1.0.0.0 5');
		return () => console.log('teardown 1.0.0.0 5 ' + (document.getElementById('m1.0.0.0') !== null));
	});
</script>

<i id="m1.0.0.0"></i>
