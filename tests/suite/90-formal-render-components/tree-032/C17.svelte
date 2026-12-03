<script>
	import { getAllContexts, hasContext } from 'svelte';
	console.log('had 0.2.1.1.0.0 0 ' + hasContext('b'));
	console.log('keys 0.2.1.1.0.0 1 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m0.2.1.1.0.0"></i>
