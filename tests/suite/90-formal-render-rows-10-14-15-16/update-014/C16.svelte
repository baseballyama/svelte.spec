<script>
	import { getAllContexts, getContext, hasContext } from 'svelte';
	$effect.pre(() => {
		console.log('init 0.1.0.1.0 0');
	});
	console.log('got 0.1.0.1.0 1 ' + String(getContext('b')));
	console.log('keys 0.1.0.1.0 2 ' + [...getAllContexts().keys()].join(','));
	console.log('had 0.1.0.1.0 3 ' + hasContext('a'));
</script>

<i id="m0.1.0.1.0"></i>
