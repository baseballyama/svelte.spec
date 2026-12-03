<script>
	import { getAllContexts, hasContext, onDestroy, setContext } from 'svelte';
	console.log('had 0.1.1 0 ' + hasContext('a'));
	setContext('a', 9);
	$effect(() => {
		console.log('run 0.1.1 2');
		return () => console.log('teardown 0.1.1 2 ' + (document.getElementById('m0.1.1') !== null));
	});
	onDestroy(() => console.log('teardown 0.1.1 3 ' + (document.getElementById('m0.1.1') !== null)));
	console.log('keys 0.1.1 4 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m0.1.1"></i>
