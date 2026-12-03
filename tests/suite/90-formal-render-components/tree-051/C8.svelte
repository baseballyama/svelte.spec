<script>
	import { getAllContexts, getContext, onDestroy, onMount } from 'svelte';
	$effect(() => {
		console.log('run 0.0.1.0.1.2 0');
		return () => console.log('teardown 0.0.1.0.1.2 0 ' + (document.getElementById('m0.0.1.0.1.2') !== null));
	});
	console.log('keys 0.0.1.0.1.2 1 ' + [...getAllContexts().keys()].join(','));
	onDestroy(() => console.log('teardown 0.0.1.0.1.2 2 ' + (document.getElementById('m0.0.1.0.1.2') !== null)));
	console.log('got 0.0.1.0.1.2 3 ' + String(getContext('b')));
	onMount(() => {
		console.log('run 0.0.1.0.1.2 4');
	});
	onMount(() => {
		console.log('run 0.0.1.0.1.2 5');
		return () => console.log('teardown 0.0.1.0.1.2 5 ' + (document.getElementById('m0.0.1.0.1.2') !== null));
	});
</script>

<i id="m0.0.1.0.1.2"></i>
