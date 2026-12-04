<script>
	import { getAllContexts, onDestroy, onMount } from 'svelte';
	onMount(() => {
		console.log('run 1.0.0.0.1 0');
		return () => console.log('teardown 1.0.0.0.1 0 ' + (document.getElementById('m1.0.0.0.1') !== null));
	});
	$effect(() => {
		console.log('run 1.0.0.0.1 1');
	});
	console.log('keys 1.0.0.0.1 2 ' + [...getAllContexts().keys()].join(','));
	onDestroy(() => console.log('teardown 1.0.0.0.1 3 ' + (document.getElementById('m1.0.0.0.1') !== null)));
	onMount(() => {
		console.log('run 1.0.0.0.1 4');
	});
	onDestroy(() => console.log('teardown 1.0.0.0.1 5 ' + (document.getElementById('m1.0.0.0.1') !== null)));
</script>

<i id="m1.0.0.0.1"></i>
