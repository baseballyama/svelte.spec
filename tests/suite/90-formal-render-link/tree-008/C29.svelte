<script>
	import { onMount } from 'svelte';
	console.log('init 2.0.1.1.1.2 0');
	onMount(() => {
		console.log('run 2.0.1.1.1.2 1');
	});
	$effect(() => {
		console.log('run 2.0.1.1.1.2 2');
	});
	onMount(() => {
		console.log('run 2.0.1.1.1.2 3');
		return () => console.log('teardown 2.0.1.1.1.2 3 ' + (document.getElementById('m2.0.1.1.1.2') !== null));
	});
</script>

<i id="m2.0.1.1.1.2"></i>
