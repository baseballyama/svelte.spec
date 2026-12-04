<script>
	import { getAllContexts, hasContext, onMount } from 'svelte';
	console.log('keys 2.0.0.0 0 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 2.0.0.0 1');
	});
	console.log('had 2.0.0.0 2 ' + hasContext('c'));
	$effect(() => {
		console.log('run 2.0.0.0 3');
		return () => console.log('teardown 2.0.0.0 3 ' + (document.getElementById('m2.0.0.0') !== null));
	});
</script>

<i id="m2.0.0.0"></i>
