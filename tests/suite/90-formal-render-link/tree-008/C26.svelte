<script>
	import { getAllContexts, setContext } from 'svelte';
	console.log('keys 2.0.1.1.0.0 0 ' + [...getAllContexts().keys()].join(','));
	setContext('c', 5);
	$effect(() => {
		console.log('run 2.0.1.1.0.0 2');
		return () => console.log('teardown 2.0.1.1.0.0 2 ' + (document.getElementById('m2.0.1.1.0.0') !== null));
	});
</script>

<i id="m2.0.1.1.0.0"></i>
