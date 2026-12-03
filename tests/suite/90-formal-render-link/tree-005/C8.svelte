<script>
	import { getAllContexts, setContext } from 'svelte';
	console.log('keys 0.1.1.0.1 0 ' + [...getAllContexts().keys()].join(','));
	console.log('keys 0.1.1.0.1 1 ' + [...getAllContexts().keys()].join(','));
	console.log('keys 0.1.1.0.1 2 ' + [...getAllContexts().keys()].join(','));
	setContext('a', 6);
	setContext('b', 1);
</script>

<i id="m0.1.1.0.1"></i>
