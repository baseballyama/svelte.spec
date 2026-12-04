<script>
	import { getAllContexts } from 'svelte';
	console.log('keys 2.0.0.1 0 ' + [...getAllContexts().keys()].join(','));
	$effect(() => {
		console.log('run 2.0.0.1 1');
		return () => console.log('teardown 2.0.0.1 1 ' + (document.getElementById('m2.0.0.1') !== null));
	});
</script>

<i id="m2.0.0.1"></i>
