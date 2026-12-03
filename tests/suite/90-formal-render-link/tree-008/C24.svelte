<script>
	import { onMount } from 'svelte';
	$effect(() => {
		console.log('run 2.0.1.0.0.1 0');
		return () => console.log('teardown 2.0.1.0.0.1 0 ' + (document.getElementById('m2.0.1.0.0.1') !== null));
	});
	onMount(() => {
		console.log('run 2.0.1.0.0.1 1');
		return () => console.log('teardown 2.0.1.0.0.1 1 ' + (document.getElementById('m2.0.1.0.0.1') !== null));
	});
	onMount(() => {
		console.log('run 2.0.1.0.0.1 2');
		return () => console.log('teardown 2.0.1.0.0.1 2 ' + (document.getElementById('m2.0.1.0.0.1') !== null));
	});
</script>

<i id="m2.0.1.0.0.1"></i>
