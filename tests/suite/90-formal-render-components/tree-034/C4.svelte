<script>
	import { onMount } from 'svelte';
	onMount(() => {
		console.log('run 0.0.0.0.0.1 0');
	});
	console.log('init 0.0.0.0.0.1 1');
	onMount(() => {
		console.log('run 0.0.0.0.0.1 2');
		return () => console.log('teardown 0.0.0.0.0.1 2 ' + (document.getElementById('m0.0.0.0.0.1') !== null));
	});
	$effect(() => {
		console.log('run 0.0.0.0.0.1 3');
		return () => console.log('teardown 0.0.0.0.0.1 3 ' + (document.getElementById('m0.0.0.0.0.1') !== null));
	});
</script>

<i id="m0.0.0.0.0.1"></i>
