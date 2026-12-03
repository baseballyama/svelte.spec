<script>
	import { getAllContexts } from 'svelte';
	console.log('keys 2.1.0.1.0 0 ' + [...getAllContexts().keys()].join(','));
	$effect(() => {
		console.log('run 2.1.0.1.0 1');
		return () => console.log('teardown 2.1.0.1.0 1 ' + (document.getElementById('m2.1.0.1.0') !== null));
	});
</script>

<i id="m2.1.0.1.0"></i>
