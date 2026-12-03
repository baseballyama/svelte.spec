<script>
	import { getAllContexts, getContext } from 'svelte';
	console.log('got 0.0.1.1.0.0 0 ' + String(getContext('c')));
	console.log('got 0.0.1.1.0.0 1 ' + String(getContext('c')));
	console.log('keys 0.0.1.1.0.0 2 ' + [...getAllContexts().keys()].join(','));
	console.log('keys 0.0.1.1.0.0 3 ' + [...getAllContexts().keys()].join(','));
	$effect(() => {
		console.log('run 0.0.1.1.0.0 4');
		return () => console.log('teardown 0.0.1.1.0.0 4 ' + (document.getElementById('m0.0.1.1.0.0') !== null));
	});
</script>

<i id="m0.0.1.1.0.0"></i>
