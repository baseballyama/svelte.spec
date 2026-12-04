<script>
	import { onDestroy, onMount, setContext } from 'svelte';
	$effect(() => {
		console.log('run 0.0.0.0.0.2 0');
		return () => console.log('teardown 0.0.0.0.0.2 0 ' + (document.getElementById('m0.0.0.0.0.2') !== null));
	});
	setContext('c', 4);
	onMount(() => {
		console.log('run 0.0.0.0.0.2 2');
	});
	$effect(() => {
		console.log('run 0.0.0.0.0.2 3');
		return () => console.log('teardown 0.0.0.0.0.2 3 ' + (document.getElementById('m0.0.0.0.0.2') !== null));
	});
	onDestroy(() => console.log('teardown 0.0.0.0.0.2 4 ' + (document.getElementById('m0.0.0.0.0.2') !== null)));
	$effect(() => {
		console.log('run 0.0.0.0.0.2 5');
		return () => console.log('teardown 0.0.0.0.0.2 5 ' + (document.getElementById('m0.0.0.0.0.2') !== null));
	});
</script>

<i id="m0.0.0.0.0.2"></i>
