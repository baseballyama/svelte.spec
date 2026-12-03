<script>
	import { getAllContexts, hasContext, onMount } from 'svelte';
	$effect(() => {
		console.log('run 2.1.0.0 0');
		return () => console.log('teardown 2.1.0.0 0 ' + (document.getElementById('m2.1.0.0') !== null));
	});
	onMount(() => {
		console.log('run 2.1.0.0 1');
	});
	console.log('had 2.1.0.0 2 ' + hasContext('c'));
	console.log('keys 2.1.0.0 3 ' + [...getAllContexts().keys()].join(','));
	$effect(() => {
		console.log('run 2.1.0.0 4');
		return () => console.log('teardown 2.1.0.0 4 ' + (document.getElementById('m2.1.0.0') !== null));
	});
</script>

<i id="m2.1.0.0"></i>
