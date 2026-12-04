<script>
	import { getAllContexts, onDestroy, onMount } from 'svelte';
	console.log('keys 0.0.1.0.2 0 ' + [...getAllContexts().keys()].join(','));
	onDestroy(() => console.log('teardown 0.0.1.0.2 1 ' + (document.getElementById('m0.0.1.0.2') !== null)));
	$effect.pre(() => {
		console.log('init 0.0.1.0.2 2');
	});
	onMount(() => {
		console.log('run 0.0.1.0.2 3');
		return () => console.log('teardown 0.0.1.0.2 3 ' + (document.getElementById('m0.0.1.0.2') !== null));
	});
	console.log('keys 0.0.1.0.2 4 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 0.0.1.0.2 5');
		return () => console.log('teardown 0.0.1.0.2 5 ' + (document.getElementById('m0.0.1.0.2') !== null));
	});
</script>

<i id="m0.0.1.0.2"></i>
