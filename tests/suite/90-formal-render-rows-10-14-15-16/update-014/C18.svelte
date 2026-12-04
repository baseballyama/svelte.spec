<script>
	import { getAllContexts } from 'svelte';
	$effect(() => {
		console.log('run 0.1.0.2.0 0');
		return () => console.log('teardown 0.1.0.2.0 0 ' + (document.getElementById('m0.1.0.2.0') !== null));
	});
	$effect.pre(() => {
		console.log('init 0.1.0.2.0 1');
	});
	console.log('keys 0.1.0.2.0 2 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m0.1.0.2.0"></i>
