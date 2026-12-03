<script>
	import { getAllContexts, hasContext } from 'svelte';
	console.log('keys 0.1.1.1 0 ' + [...getAllContexts().keys()].join(','));
	console.log('had 0.1.1.1 1 ' + hasContext('c'));
</script>

<i id="m0.1.1.1"></i>
