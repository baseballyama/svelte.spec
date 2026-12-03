<script>
	import { getAllContexts, hasContext, setContext } from 'svelte';
	$effect.pre(() => {
		console.log('init 0.1.0.1 0');
	});
	console.log('had 0.1.0.1 1 ' + hasContext('a'));
	setContext('b', 1);
	console.log('keys 0.1.0.1 3 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m0.1.0.1"></i>
