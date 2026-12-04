<script>
	import { getAllContexts, hasContext, setContext } from 'svelte';
	console.log('keys 0.0.1.1.0 0 ' + [...getAllContexts().keys()].join(','));
	console.log('had 0.0.1.1.0 1 ' + hasContext('a'));
	setContext('c', 8);
	console.log('had 0.0.1.1.0 3 ' + hasContext('c'));
</script>

<i id="m0.0.1.1.0"></i>
