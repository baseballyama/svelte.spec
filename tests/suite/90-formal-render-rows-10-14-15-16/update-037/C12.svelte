<script>
	import { getAllContexts, hasContext } from 'svelte';
	console.log('had 1.0.0.0.0 0 ' + hasContext('c'));
	console.log('keys 1.0.0.0.0 1 ' + [...getAllContexts().keys()].join(','));
	$effect(() => {
		console.log('run 1.0.0.0.0 2');
		return () => console.log('teardown 1.0.0.0.0 2 ' + (document.getElementById('m1.0.0.0.0') !== null));
	});
</script>

<i id="m1.0.0.0.0"></i>
