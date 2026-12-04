<script>
	import { getAllContexts, getContext, hasContext } from 'svelte';
	console.log('had 0.0.1.0.1 0 ' + hasContext('b'));
	console.log('got 0.0.1.0.1 1 ' + String(getContext('c')));
	console.log('init 0.0.1.0.1 2');
	$effect(() => {
		console.log('run 0.0.1.0.1 3');
	});
	console.log('keys 0.0.1.0.1 4 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m0.0.1.0.1"></i>
