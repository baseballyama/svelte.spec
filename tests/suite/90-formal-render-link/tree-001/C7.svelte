<script>
	import { onMount } from 'svelte';
	$effect(() => {
		console.log('run 0.1.0.0.0 0');
	});
	onMount(() => {
		console.log('run 0.1.0.0.0 1');
		return () => console.log('teardown 0.1.0.0.0 1 ' + (document.getElementById('m0.1.0.0.0') !== null));
	});
	onMount(() => {
		console.log('run 0.1.0.0.0 2');
	});
	$effect(() => {
		console.log('run 0.1.0.0.0 3');
		return () => console.log('teardown 0.1.0.0.0 3 ' + (document.getElementById('m0.1.0.0.0') !== null));
	});
</script>

<i id="m0.1.0.0.0"></i>
