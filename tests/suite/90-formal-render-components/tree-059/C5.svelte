<script>
	import { getAllContexts, hasContext, onMount } from 'svelte';
	console.log('keys 0.0.0.0.2 0 ' + [...getAllContexts().keys()].join(','));
	console.log('init 0.0.0.0.2 1');
	console.log('had 0.0.0.0.2 2 ' + hasContext('a'));
	onMount(() => {
		console.log('run 0.0.0.0.2 3');
		return () => console.log('teardown 0.0.0.0.2 3 ' + (document.getElementById('m0.0.0.0.2') !== null));
	});
</script>

<i id="m0.0.0.0.2"></i>
