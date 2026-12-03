<script>
	import { getAllContexts, getContext } from 'svelte';
	console.log('got 1.0.0.1.0.2 0 ' + String(getContext('b')));
	console.log('keys 1.0.0.1.0.2 1 ' + [...getAllContexts().keys()].join(','));
	$effect(() => {
		console.log('run 1.0.0.1.0.2 2');
		return () => console.log('teardown 1.0.0.1.0.2 2 ' + (document.getElementById('m1.0.0.1.0.2') !== null));
	});
</script>

<i id="m1.0.0.1.0.2"></i>
