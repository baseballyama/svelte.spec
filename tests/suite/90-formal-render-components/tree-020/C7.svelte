<script>
	import { getAllContexts, hasContext, onDestroy, onMount } from 'svelte';
	console.log('keys 0.0.0.1.1.0 0 ' + [...getAllContexts().keys()].join(','));
	console.log('had 0.0.0.1.1.0 1 ' + hasContext('b'));
	onMount(() => {
		console.log('run 0.0.0.1.1.0 2');
		return () => console.log('teardown 0.0.0.1.1.0 2 ' + (document.getElementById('m0.0.0.1.1.0') !== null));
	});
	onDestroy(() => console.log('teardown 0.0.0.1.1.0 3 ' + (document.getElementById('m0.0.0.1.1.0') !== null)));
</script>

<i id="m0.0.0.1.1.0"></i>
