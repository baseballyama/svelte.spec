<script>
	import { getAllContexts, onDestroy, onMount, setContext } from 'svelte';
	onMount(() => {
		console.log('run 0.0.0.1.1 0');
		return () => console.log('teardown 0.0.0.1.1 0 ' + (document.getElementById('m0.0.0.1.1') !== null));
	});
	setContext('b', 6);
	console.log('keys 0.0.0.1.1 2 ' + [...getAllContexts().keys()].join(','));
	console.log('keys 0.0.0.1.1 3 ' + [...getAllContexts().keys()].join(','));
	onDestroy(() => console.log('teardown 0.0.0.1.1 4 ' + (document.getElementById('m0.0.0.1.1') !== null)));
	$effect(() => {
		console.log('run 0.0.0.1.1 5');
		return () => console.log('teardown 0.0.0.1.1 5 ' + (document.getElementById('m0.0.0.1.1') !== null));
	});
</script>

<i id="m0.0.0.1.1"></i>
