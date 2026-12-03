<script>
	import { getAllContexts, getContext, hasContext } from 'svelte';
	console.log('had 0.1.0.0 0 ' + hasContext('c'));
	console.log('got 0.1.0.0 1 ' + String(getContext('c')));
	console.log('had 0.1.0.0 2 ' + hasContext('b'));
	console.log('keys 0.1.0.0 3 ' + [...getAllContexts().keys()].join(','));
	console.log('got 0.1.0.0 4 ' + String(getContext('c')));
</script>

<i id="m0.1.0.0"></i>
