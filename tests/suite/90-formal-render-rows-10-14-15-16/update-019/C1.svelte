<script>
	import { getAllContexts, hasContext, onDestroy, onMount, setContext } from 'svelte';
	console.log('keys 0 0 ' + [...getAllContexts().keys()].join(','));
	onDestroy(() => console.log('teardown 0 1 ' + (document.getElementById('m0') !== null)));
	setContext('b', 3);
	onMount(() => {
		console.log('run 0 3');
		return () => console.log('teardown 0 3 ' + (document.getElementById('m0') !== null));
	});
	console.log('had 0 4 ' + hasContext('c'));
</script>

<i id="m0"></i>
