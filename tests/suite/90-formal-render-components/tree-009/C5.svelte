<script>
	import { onMount } from 'svelte';
	$effect(() => {
		console.log('run 2.0 0');
	});
	onMount(() => {
		console.log('run 2.0 1');
		return () => console.log('teardown 2.0 1 ' + (document.getElementById('m2.0') !== null));
	});
	console.log('init 2.0 2');
	console.log('init 2.0 3');
</script>

<i id="m2.0"></i>
