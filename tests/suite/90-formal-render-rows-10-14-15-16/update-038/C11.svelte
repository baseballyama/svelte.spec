<script>
	import { getAllContexts } from 'svelte';
	console.log('keys 0.1.0.2.0.2 0 ' + [...getAllContexts().keys()].join(','));
	console.log('init 0.1.0.2.0.2 1');
	$effect(() => {
		console.log('run 0.1.0.2.0.2 2');
		return () => console.log('teardown 0.1.0.2.0.2 2 ' + (document.getElementById('m0.1.0.2.0.2') !== null));
	});
</script>

<i id="m0.1.0.2.0.2"></i>
