<script>
	import { getAllContexts, onDestroy, onMount, setContext } from 'svelte';
	console.log('keys 0.1.0.0.0 0 ' + [...getAllContexts().keys()].join(','));
	onDestroy(() => console.log('teardown 0.1.0.0.0 1 ' + (document.getElementById('m0.1.0.0.0') !== null)));
	setContext('a', 3);
	onMount(() => {
		console.log('run 0.1.0.0.0 3');
		return () => console.log('teardown 0.1.0.0.0 3 ' + (document.getElementById('m0.1.0.0.0') !== null));
	});
</script>

<i id="m0.1.0.0.0"></i>
