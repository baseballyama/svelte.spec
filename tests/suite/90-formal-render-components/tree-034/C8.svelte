<script>
	import { getAllContexts, hasContext } from 'svelte';
	console.log('keys 0.0.0.1 0 ' + [...getAllContexts().keys()].join(','));
	$effect(() => {
		console.log('run 0.0.0.1 1');
		return () => console.log('teardown 0.0.0.1 1 ' + (document.getElementById('m0.0.0.1') !== null));
	});
	console.log('had 0.0.0.1 2 ' + hasContext('c'));
	$effect(() => {
		console.log('run 0.0.0.1 3');
		return () => console.log('teardown 0.0.0.1 3 ' + (document.getElementById('m0.0.0.1') !== null));
	});
	$effect(() => {
		console.log('run 0.0.0.1 4');
		return () => console.log('teardown 0.0.0.1 4 ' + (document.getElementById('m0.0.0.1') !== null));
	});
</script>

<i id="m0.0.0.1"></i>
