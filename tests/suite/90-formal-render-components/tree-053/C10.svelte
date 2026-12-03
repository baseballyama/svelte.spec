<script>
	import { getAllContexts, setContext } from 'svelte';
	setContext('c', 5);
	console.log('keys 0.1.0.0.2 1 ' + [...getAllContexts().keys()].join(','));
	$effect.pre(() => {
		console.log('init 0.1.0.0.2 2');
	});
	$effect(() => {
		console.log('run 0.1.0.0.2 3');
		return () => console.log('teardown 0.1.0.0.2 3 ' + (document.getElementById('m0.1.0.0.2') !== null));
	});
</script>

<i id="m0.1.0.0.2"></i>
