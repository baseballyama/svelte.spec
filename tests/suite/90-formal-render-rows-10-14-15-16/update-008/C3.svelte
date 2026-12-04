<script>
	import { onDestroy, onMount } from 'svelte';
	$effect(() => {
		console.log('run 0.0.0.0.0.0 0');
	});
	onMount(() => {
		console.log('run 0.0.0.0.0.0 1');
		return () => console.log('teardown 0.0.0.0.0.0 1 ' + (document.getElementById('m0.0.0.0.0.0') !== null));
	});
	$effect(() => {
		console.log('run 0.0.0.0.0.0 2');
		return () => console.log('teardown 0.0.0.0.0.0 2 ' + (document.getElementById('m0.0.0.0.0.0') !== null));
	});
	onMount(() => {
		console.log('run 0.0.0.0.0.0 3');
		return () => console.log('teardown 0.0.0.0.0.0 3 ' + (document.getElementById('m0.0.0.0.0.0') !== null));
	});
	onDestroy(() => console.log('teardown 0.0.0.0.0.0 4 ' + (document.getElementById('m0.0.0.0.0.0') !== null)));
	onMount(() => {
		console.log('run 0.0.0.0.0.0 5');
		return () => console.log('teardown 0.0.0.0.0.0 5 ' + (document.getElementById('m0.0.0.0.0.0') !== null));
	});
</script>

<i id="m0.0.0.0.0.0"></i>
