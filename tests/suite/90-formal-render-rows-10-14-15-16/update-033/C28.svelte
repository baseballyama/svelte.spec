<script>
	import { onDestroy, onMount } from 'svelte';
	$effect(() => {
		console.log('run 0.2.1.1.0.2 0');
		return () => console.log('teardown 0.2.1.1.0.2 0 ' + (document.getElementById('m0.2.1.1.0.2') !== null));
	});
	onMount(() => {
		console.log('run 0.2.1.1.0.2 1');
		return () => console.log('teardown 0.2.1.1.0.2 1 ' + (document.getElementById('m0.2.1.1.0.2') !== null));
	});
	$effect(() => {
		console.log('run 0.2.1.1.0.2 2');
		return () => console.log('teardown 0.2.1.1.0.2 2 ' + (document.getElementById('m0.2.1.1.0.2') !== null));
	});
	onDestroy(() => console.log('teardown 0.2.1.1.0.2 3 ' + (document.getElementById('m0.2.1.1.0.2') !== null)));
</script>

<i id="m0.2.1.1.0.2"></i>
