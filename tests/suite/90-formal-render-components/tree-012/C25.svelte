<script>
	import { onMount } from 'svelte';
	console.log('init 1.0.2.0.0 0');
	$effect(() => {
		console.log('run 1.0.2.0.0 1');
		return () => console.log('teardown 1.0.2.0.0 1 ' + (document.getElementById('m1.0.2.0.0') !== null));
	});
	console.log('init 1.0.2.0.0 2');
	console.log('init 1.0.2.0.0 3');
	onMount(() => {
		console.log('run 1.0.2.0.0 4');
	});
</script>

<i id="m1.0.2.0.0"></i>
