<script>
	import { getAllContexts, onDestroy, onMount, setContext } from 'svelte';
	console.log('keys 2.0.0.0.1.0 0 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 2.0.0.0.1.0 1');
		return () => console.log('teardown 2.0.0.0.1.0 1 ' + (document.getElementById('m2.0.0.0.1.0') !== null));
	});
	onDestroy(() => console.log('teardown 2.0.0.0.1.0 2 ' + (document.getElementById('m2.0.0.0.1.0') !== null)));
	setContext('a', 4);
	console.log('keys 2.0.0.0.1.0 4 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m2.0.0.0.1.0"></i>
