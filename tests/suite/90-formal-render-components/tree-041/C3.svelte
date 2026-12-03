<script>
	import { getAllContexts, hasContext } from 'svelte';
	console.log('init 0.0.0.0.0.0 0');
	$effect(() => {
		console.log('run 0.0.0.0.0.0 1');
		return () => console.log('teardown 0.0.0.0.0.0 1 ' + (document.getElementById('m0.0.0.0.0.0') !== null));
	});
	console.log('had 0.0.0.0.0.0 2 ' + hasContext('b'));
	$effect.pre(() => {
		console.log('init 0.0.0.0.0.0 3');
	});
	console.log('keys 0.0.0.0.0.0 4 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m0.0.0.0.0.0"></i>
