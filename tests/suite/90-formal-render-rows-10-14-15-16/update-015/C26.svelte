<script>
	import { getAllContexts } from 'svelte';
	console.log('keys 1.0.1.0.0 0 ' + [...getAllContexts().keys()].join(','));
	$effect(() => {
		console.log('run 1.0.1.0.0 1');
		return () => console.log('teardown 1.0.1.0.0 1 ' + (document.getElementById('m1.0.1.0.0') !== null));
	});
	console.log('init 1.0.1.0.0 2');
	console.log('keys 1.0.1.0.0 3 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m1.0.1.0.0"></i>
