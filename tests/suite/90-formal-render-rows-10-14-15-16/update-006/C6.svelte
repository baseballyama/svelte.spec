<script>
	import { getAllContexts, getContext, setContext } from 'svelte';
	setContext('c', 3);
	console.log('keys 0.0.1.0.0 1 ' + [...getAllContexts().keys()].join(','));
	console.log('got 0.0.1.0.0 2 ' + String(getContext('b')));
	$effect(() => {
		console.log('run 0.0.1.0.0 3');
		return () => console.log('teardown 0.0.1.0.0 3 ' + (document.getElementById('m0.0.1.0.0') !== null));
	});
</script>

<i id="m0.0.1.0.0"></i>
