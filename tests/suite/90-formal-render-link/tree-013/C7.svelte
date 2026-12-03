<script>
	import { onMount } from 'svelte';
	onMount(() => {
		console.log('run 1.1.0.0 0');
		return () => console.log('teardown 1.1.0.0 0 ' + (document.getElementById('m1.1.0.0') !== null));
	});
	$effect(() => {
		console.log('run 1.1.0.0 1');
	});
	console.log('init 1.1.0.0 2');
	$effect(() => {
		console.log('run 1.1.0.0 3');
		return () => console.log('teardown 1.1.0.0 3 ' + (document.getElementById('m1.1.0.0') !== null));
	});
</script>

<i id="m1.1.0.0"></i>
