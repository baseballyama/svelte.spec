<script>
	import { getAllContexts, getContext, hasContext } from 'svelte';
	console.log('keys 0.0.1.1 0 ' + [...getAllContexts().keys()].join(','));
	console.log('got 0.0.1.1 1 ' + String(getContext('a')));
	console.log('had 0.0.1.1 2 ' + hasContext('c'));
	console.log('got 0.0.1.1 3 ' + String(getContext('a')));
	console.log('got 0.0.1.1 4 ' + String(getContext('b')));
</script>

<i id="m0.0.1.1"></i>
