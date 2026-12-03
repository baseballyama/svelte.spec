<script>
	import { getAllContexts, hasContext, onDestroy, onMount, setContext } from 'svelte';
	setContext('a', 3);
	console.log('keys 0.0.1.0 1 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 0.0.1.0 2');
		return () => console.log('teardown 0.0.1.0 2 ' + (document.getElementById('m0.0.1.0') !== null));
	});
	console.log('had 0.0.1.0 3 ' + hasContext('a'));
	onDestroy(() => console.log('teardown 0.0.1.0 4 ' + (document.getElementById('m0.0.1.0') !== null)));
</script>

<i id="m0.0.1.0"></i>
