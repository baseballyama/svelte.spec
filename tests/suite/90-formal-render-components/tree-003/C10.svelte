<script>
	import { getAllContexts, hasContext } from 'svelte';
	console.log('keys 0.0.1.0.1.1 0 ' + [...getAllContexts().keys()].join(','));
	console.log('init 0.0.1.0.1.1 1');
	console.log('had 0.0.1.0.1.1 2 ' + hasContext('c'));
</script>

<i id="m0.0.1.0.1.1"></i>
