<script>
	import { getAllContexts, getContext } from 'svelte';
	console.log('keys 0.0.0.2.0 0 ' + [...getAllContexts().keys()].join(','));
	$effect(() => {
		console.log('run 0.0.0.2.0 1');
		return () => console.log('teardown 0.0.0.2.0 1 ' + (document.getElementById('m0.0.0.2.0') !== null));
	});
	console.log('got 0.0.0.2.0 2 ' + String(getContext('b')));
</script>

<i id="m0.0.0.2.0"></i>
