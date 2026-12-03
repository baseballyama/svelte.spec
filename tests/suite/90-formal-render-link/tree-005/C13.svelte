<script>
	import { getAllContexts, getContext, hasContext, setContext } from 'svelte';
	setContext('c', 2);
	console.log('keys 0.2.1.0 1 ' + [...getAllContexts().keys()].join(','));
	setContext('b', 7);
	console.log('got 0.2.1.0 3 ' + String(getContext('a')));
	console.log('had 0.2.1.0 4 ' + hasContext('b'));
</script>

<i id="m0.2.1.0"></i>
