<script>
	import { getAllContexts } from 'svelte';
	console.log('init 0.1.0.0 0');
	console.log('keys 0.1.0.0 1 ' + [...getAllContexts().keys()].join(','));
	$effect(() => {
		console.log('run 0.1.0.0 2');
		return () => console.log('teardown 0.1.0.0 2 ' + (document.getElementById('m0.1.0.0') !== null));
	});
</script>

<i id="m0.1.0.0"></i>
