<script>
	import { getAllContexts, getContext, hasContext } from 'svelte';
	$effect(() => {
		console.log('run 0.1.0 0');
		return () => console.log('teardown 0.1.0 0 ' + (document.getElementById('m0.1.0') !== null));
	});
	console.log('had 0.1.0 1 ' + hasContext('c'));
	console.log('got 0.1.0 2 ' + String(getContext('c')));
	console.log('keys 0.1.0 3 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m0.1.0"></i>
