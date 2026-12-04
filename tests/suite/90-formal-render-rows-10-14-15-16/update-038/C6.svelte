<script>
	import { onDestroy, onMount } from 'svelte';
	onMount(() => {
		console.log('run 0.1.0.1.0.1 0');
		return () => console.log('teardown 0.1.0.1.0.1 0 ' + (document.getElementById('m0.1.0.1.0.1') !== null));
	});
	onMount(() => {
		console.log('run 0.1.0.1.0.1 1');
	});
	onDestroy(() => console.log('teardown 0.1.0.1.0.1 2 ' + (document.getElementById('m0.1.0.1.0.1') !== null)));
	$effect(() => {
		console.log('run 0.1.0.1.0.1 3');
		return () => console.log('teardown 0.1.0.1.0.1 3 ' + (document.getElementById('m0.1.0.1.0.1') !== null));
	});
</script>

<i id="m0.1.0.1.0.1"></i>
