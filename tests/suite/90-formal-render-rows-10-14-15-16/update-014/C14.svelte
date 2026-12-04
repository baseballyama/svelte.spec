<script>
	import { getAllContexts, getContext } from 'svelte';
	console.log('got 0.1.0.0.0.2 0 ' + String(getContext('c')));
	console.log('keys 0.1.0.0.0.2 1 ' + [...getAllContexts().keys()].join(','));
	console.log('keys 0.1.0.0.0.2 2 ' + [...getAllContexts().keys()].join(','));
	$effect(() => {
		console.log('run 0.1.0.0.0.2 3');
		return () => console.log('teardown 0.1.0.0.0.2 3 ' + (document.getElementById('m0.1.0.0.0.2') !== null));
	});
</script>

<i id="m0.1.0.0.0.2"></i>
