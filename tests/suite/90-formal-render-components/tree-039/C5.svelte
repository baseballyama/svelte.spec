<script>
	import { getAllContexts, onDestroy, onMount } from 'svelte';
	onMount(() => {
		console.log('run 0.0.0.1.0.0 0');
		return () => console.log('teardown 0.0.0.1.0.0 0 ' + (document.getElementById('m0.0.0.1.0.0') !== null));
	});
	console.log('keys 0.0.0.1.0.0 1 ' + [...getAllContexts().keys()].join(','));
	console.log('keys 0.0.0.1.0.0 2 ' + [...getAllContexts().keys()].join(','));
	onDestroy(() => console.log('teardown 0.0.0.1.0.0 3 ' + (document.getElementById('m0.0.0.1.0.0') !== null)));
	$effect(() => {
		console.log('run 0.0.0.1.0.0 4');
		return () => console.log('teardown 0.0.0.1.0.0 4 ' + (document.getElementById('m0.0.0.1.0.0') !== null));
	});
</script>

<i id="m0.0.0.1.0.0"></i>
