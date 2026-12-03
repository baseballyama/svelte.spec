<script>
	import { getAllContexts, hasContext, onMount, setContext } from 'svelte';
	console.log('had 0.0.0.0 0 ' + hasContext('b'));
	console.log('keys 0.0.0.0 1 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 0.0.0.0 2');
	});
	setContext('a', 8);
	$effect(() => {
		console.log('run 0.0.0.0 4');
		return () => console.log('teardown 0.0.0.0 4 ' + (document.getElementById('m0.0.0.0') !== null));
	});
</script>

<i id="m0.0.0.0"></i>
