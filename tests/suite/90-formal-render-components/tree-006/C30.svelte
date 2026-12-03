<script>
	import { getAllContexts } from 'svelte';
	$effect(() => {
		console.log('run 2.1.0.1.1 0');
		return () => console.log('teardown 2.1.0.1.1 0 ' + (document.getElementById('m2.1.0.1.1') !== null));
	});
	console.log('keys 2.1.0.1.1 1 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m2.1.0.1.1"></i>
