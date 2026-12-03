<script>
	import { getAllContexts } from 'svelte';
	$effect(() => {
		console.log('run 0.0.1.0 0');
		return () => console.log('teardown 0.0.1.0 0 ' + (document.getElementById('m0.0.1.0') !== null));
	});
	console.log('keys 0.0.1.0 1 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m0.0.1.0"></i>
