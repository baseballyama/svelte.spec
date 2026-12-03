<script>
	import { getAllContexts, getContext, hasContext } from 'svelte';
	console.log('had 0.1.1.2 0 ' + hasContext('c'));
	console.log('keys 0.1.1.2 1 ' + [...getAllContexts().keys()].join(','));
	console.log('got 0.1.1.2 2 ' + String(getContext('a')));
</script>

<i id="m0.1.1.2"></i>
