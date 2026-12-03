<script>
	import { getAllContexts, onDestroy, onMount } from 'svelte';
	onDestroy(() => console.log('teardown 1.1.0.1 0 ' + (document.getElementById('m1.1.0.1') !== null)));
	console.log('keys 1.1.0.1 1 ' + [...getAllContexts().keys()].join(','));
	console.log('keys 1.1.0.1 2 ' + [...getAllContexts().keys()].join(','));
	console.log('init 1.1.0.1 3');
	onMount(() => {
		console.log('run 1.1.0.1 4');
	});
	$effect(() => {
		console.log('run 1.1.0.1 5');
		return () => console.log('teardown 1.1.0.1 5 ' + (document.getElementById('m1.1.0.1') !== null));
	});
</script>

<i id="m1.1.0.1"></i>
