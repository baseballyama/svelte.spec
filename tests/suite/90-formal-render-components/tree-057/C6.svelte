<script>
	import { getAllContexts, hasContext, onDestroy, onMount } from 'svelte';
	onMount(() => {
		console.log('run 0.1.0.0.0.2 0');
		return () => console.log('teardown 0.1.0.0.0.2 0 ' + (document.getElementById('m0.1.0.0.0.2') !== null));
	});
	console.log('init 0.1.0.0.0.2 1');
	console.log('had 0.1.0.0.0.2 2 ' + hasContext('a'));
	console.log('keys 0.1.0.0.0.2 3 ' + [...getAllContexts().keys()].join(','));
	console.log('init 0.1.0.0.0.2 4');
	onDestroy(() => console.log('teardown 0.1.0.0.0.2 5 ' + (document.getElementById('m0.1.0.0.0.2') !== null)));
</script>

<i id="m0.1.0.0.0.2"></i>
