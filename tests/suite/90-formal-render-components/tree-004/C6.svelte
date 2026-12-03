<script>
	import { getAllContexts, hasContext } from 'svelte';
	console.log('had 0.0.1.0.0 0 ' + hasContext('a'));
	console.log('keys 0.0.1.0.0 1 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m0.0.1.0.0"></i>
