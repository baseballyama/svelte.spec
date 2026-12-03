<script>
	import { onDestroy, onMount } from 'svelte';
	console.log('init 1.1.1.1.0.0 0');
	onMount(() => {
		console.log('run 1.1.1.1.0.0 1');
		return () => console.log('teardown 1.1.1.1.0.0 1 ' + (document.getElementById('m1.1.1.1.0.0') !== null));
	});
	$effect(() => {
		console.log('run 1.1.1.1.0.0 2');
		return () => console.log('teardown 1.1.1.1.0.0 2 ' + (document.getElementById('m1.1.1.1.0.0') !== null));
	});
	onDestroy(() => console.log('teardown 1.1.1.1.0.0 3 ' + (document.getElementById('m1.1.1.1.0.0') !== null)));
</script>

<i id="m1.1.1.1.0.0"></i>
