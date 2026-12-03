<script>
	import { onDestroy, onMount, setContext } from 'svelte';
	onMount(() => {
		console.log('run 1.0.1.0.0.0 0');
	});
	setContext('c', 4);
	console.log('init 1.0.1.0.0.0 2');
	onDestroy(() => console.log('teardown 1.0.1.0.0.0 3 ' + (document.getElementById('m1.0.1.0.0.0') !== null)));
	$effect(() => {
		console.log('run 1.0.1.0.0.0 4');
		return () => console.log('teardown 1.0.1.0.0.0 4 ' + (document.getElementById('m1.0.1.0.0.0') !== null));
	});
</script>

<i id="m1.0.1.0.0.0"></i>
