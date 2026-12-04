<script>
	import { getAllContexts, setContext } from 'svelte';
	console.log('keys 1.0.0.0.0 0 ' + [...getAllContexts().keys()].join(','));
	setContext('b', 6);
	$effect(() => {
		console.log('run 1.0.0.0.0 2');
		return () => console.log('teardown 1.0.0.0.0 2 ' + (document.getElementById('m1.0.0.0.0') !== null));
	});
</script>

<i id="m1.0.0.0.0"></i>
