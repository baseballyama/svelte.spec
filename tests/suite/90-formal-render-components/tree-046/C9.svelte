<script>
	import { getAllContexts, onDestroy, onMount } from 'svelte';
	console.log('keys 1.1.0.0 0 ' + [...getAllContexts().keys()].join(','));
	$effect(() => {
		console.log('run 1.1.0.0 1');
		return () => console.log('teardown 1.1.0.0 1 ' + (document.getElementById('m1.1.0.0') !== null));
	});
	onMount(() => {
		console.log('run 1.1.0.0 2');
		return () => console.log('teardown 1.1.0.0 2 ' + (document.getElementById('m1.1.0.0') !== null));
	});
	$effect(() => {
		console.log('run 1.1.0.0 3');
	});
	onDestroy(() => console.log('teardown 1.1.0.0 4 ' + (document.getElementById('m1.1.0.0') !== null)));
</script>

<i id="m1.1.0.0"></i>
