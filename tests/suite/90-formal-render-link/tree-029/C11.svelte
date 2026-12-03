<script>
	import { getAllContexts, setContext } from 'svelte';
	setContext('a', 7);
	console.log('keys 0.0.1.1.0 1 ' + [...getAllContexts().keys()].join(','));
	$effect(() => {
		console.log('run 0.0.1.1.0 2');
		return () => console.log('teardown 0.0.1.1.0 2 ' + (document.getElementById('m0.0.1.1.0') !== null));
	});
</script>

<i id="m0.0.1.1.0"></i>
