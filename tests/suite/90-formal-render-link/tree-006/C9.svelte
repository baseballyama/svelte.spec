<script>
	import { getAllContexts, hasContext, setContext } from 'svelte';
	setContext('a', 4);
	console.log('keys 0.1.0.0.0 1 ' + [...getAllContexts().keys()].join(','));
	console.log('had 0.1.0.0.0 2 ' + hasContext('b'));
</script>

<i id="m0.1.0.0.0"></i>
