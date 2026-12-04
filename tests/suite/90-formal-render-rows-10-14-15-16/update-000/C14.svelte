<script>
	import { getAllContexts, getContext, hasContext, onDestroy } from 'svelte';
	console.log('keys 0.1.0.0.1 0 ' + [...getAllContexts().keys()].join(','));
	$effect.pre(() => {
		console.log('init 0.1.0.0.1 1');
	});
	console.log('keys 0.1.0.0.1 2 ' + [...getAllContexts().keys()].join(','));
	console.log('had 0.1.0.0.1 3 ' + hasContext('a'));
	console.log('got 0.1.0.0.1 4 ' + String(getContext('c')));
	onDestroy(() => console.log('teardown 0.1.0.0.1 5 ' + (document.getElementById('m0.1.0.0.1') !== null)));
</script>

<i id="m0.1.0.0.1"></i>
