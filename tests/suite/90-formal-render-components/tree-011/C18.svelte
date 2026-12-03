<script>
	import { getAllContexts, setContext } from 'svelte';
	console.log('keys 1.1.1.0.0 0 ' + [...getAllContexts().keys()].join(','));
	setContext('a', 2);
	$effect(() => {
		console.log('run 1.1.1.0.0 2');
		return () => console.log('teardown 1.1.1.0.0 2 ' + (document.getElementById('m1.1.1.0.0') !== null));
	});
</script>

<i id="m1.1.1.0.0"></i>
