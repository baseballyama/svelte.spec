<script>
	import { getAllContexts, hasContext } from 'svelte';
	console.log('had 2.0.2.0 0 ' + hasContext('b'));
	console.log('had 2.0.2.0 1 ' + hasContext('b'));
	console.log('keys 2.0.2.0 2 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m2.0.2.0"></i>
