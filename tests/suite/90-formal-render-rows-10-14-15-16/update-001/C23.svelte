<script>
	import { getAllContexts, hasContext, onDestroy } from 'svelte';
	$effect.pre(() => {
		console.log('init 2.0.1.1 0');
	});
	onDestroy(() => console.log('teardown 2.0.1.1 1 ' + (document.getElementById('m2.0.1.1') !== null)));
	console.log('had 2.0.1.1 2 ' + hasContext('c'));
	console.log('init 2.0.1.1 3');
	console.log('keys 2.0.1.1 4 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m2.0.1.1"></i>
