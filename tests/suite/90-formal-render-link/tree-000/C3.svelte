<script>
	import { getAllContexts, hasContext, onMount } from 'svelte';
	console.log('had 0.0.0.0.0.0 0 ' + hasContext('b'));
	console.log('init 0.0.0.0.0.0 1');
	console.log('keys 0.0.0.0.0.0 2 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 0.0.0.0.0.0 3');
		return () => console.log('teardown 0.0.0.0.0.0 3 ' + (document.getElementById('m0.0.0.0.0.0') !== null));
	});
</script>

<i id="m0.0.0.0.0.0"></i>
