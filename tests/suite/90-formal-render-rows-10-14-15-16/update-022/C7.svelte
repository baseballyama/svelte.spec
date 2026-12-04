<script>
	import { getAllContexts, getContext, hasContext, setContext } from 'svelte';
	console.log('got 0.0.1.0.2 0 ' + String(getContext('a')));
	setContext('a', 2);
	console.log('had 0.0.1.0.2 2 ' + hasContext('a'));
	console.log('keys 0.0.1.0.2 3 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m0.0.1.0.2"></i>
