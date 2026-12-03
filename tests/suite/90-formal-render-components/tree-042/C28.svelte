<script>
	import { getAllContexts, setContext } from 'svelte';
	setContext('c', 7);
	console.log('keys 2.1.0.0 1 ' + [...getAllContexts().keys()].join(','));
	$effect(() => {
		console.log('run 2.1.0.0 2');
		return () => console.log('teardown 2.1.0.0 2 ' + (document.getElementById('m2.1.0.0') !== null));
	});
	$effect(() => {
		console.log('run 2.1.0.0 3');
		return () => console.log('teardown 2.1.0.0 3 ' + (document.getElementById('m2.1.0.0') !== null));
	});
</script>

<i id="m2.1.0.0"></i>
