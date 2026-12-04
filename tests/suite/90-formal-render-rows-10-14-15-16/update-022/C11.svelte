<script>
	import { getAllContexts, getContext, onDestroy, onMount } from 'svelte';
	onMount(() => {
		console.log('run 0.1.0.0.2 0');
		return () => console.log('teardown 0.1.0.0.2 0 ' + (document.getElementById('m0.1.0.0.2') !== null));
	});
	$effect(() => {
		console.log('run 0.1.0.0.2 1');
		return () => console.log('teardown 0.1.0.0.2 1 ' + (document.getElementById('m0.1.0.0.2') !== null));
	});
	onDestroy(() => console.log('teardown 0.1.0.0.2 2 ' + (document.getElementById('m0.1.0.0.2') !== null)));
	console.log('got 0.1.0.0.2 3 ' + String(getContext('c')));
	console.log('keys 0.1.0.0.2 4 ' + [...getAllContexts().keys()].join(','));
	$effect(() => {
		console.log('run 0.1.0.0.2 5');
		return () => console.log('teardown 0.1.0.0.2 5 ' + (document.getElementById('m0.1.0.0.2') !== null));
	});
</script>

<i id="m0.1.0.0.2"></i>
