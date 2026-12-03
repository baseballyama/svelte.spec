<script>
	import { getAllContexts, hasContext, onMount } from 'svelte';
	console.log('had 0.0 0 ' + hasContext('b'));
	$effect(() => {
		console.log('run 0.0 1');
		return () => console.log('teardown 0.0 1 ' + (document.getElementById('m0.0') !== null));
	});
	onMount(() => {
		console.log('run 0.0 2');
	});
	console.log('keys 0.0 3 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m0.0"></i>
