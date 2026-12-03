<script>
	import { getAllContexts, hasContext, onDestroy } from 'svelte';
	console.log('keys 1.0.0.1.1 0 ' + [...getAllContexts().keys()].join(','));
	onDestroy(() => console.log('teardown 1.0.0.1.1 1 ' + (document.getElementById('m1.0.0.1.1') !== null)));
	console.log('had 1.0.0.1.1 2 ' + hasContext('c'));
	$effect.pre(() => {
		console.log('init 1.0.0.1.1 3');
	});
	console.log('keys 1.0.0.1.1 4 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m1.0.0.1.1"></i>
