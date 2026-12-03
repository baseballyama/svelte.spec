<script>
	import { onDestroy, onMount } from 'svelte';
	console.log('init 2.0.0.0.1 0');
	onMount(() => {
		console.log('run 2.0.0.0.1 1');
		return () => console.log('teardown 2.0.0.0.1 1 ' + (document.getElementById('m2.0.0.0.1') !== null));
	});
	$effect(() => {
		console.log('run 2.0.0.0.1 2');
	});
	onDestroy(() => console.log('teardown 2.0.0.0.1 3 ' + (document.getElementById('m2.0.0.0.1') !== null)));
</script>

<i id="m2.0.0.0.1"></i>
