<script>
	import { getAllContexts, setContext } from 'svelte';
	console.log('keys 1.0.0.0.1 0 ' + [...getAllContexts().keys()].join(','));
	setContext('a', 5);
	$effect(() => {
		console.log('run 1.0.0.0.1 2');
	});
	setContext('c', 4);
	console.log('keys 1.0.0.0.1 4 ' + [...getAllContexts().keys()].join(','));
	$effect(() => {
		console.log('run 1.0.0.0.1 5');
		return () => console.log('teardown 1.0.0.0.1 5 ' + (document.getElementById('m1.0.0.0.1') !== null));
	});
</script>

<i id="m1.0.0.0.1"></i>
