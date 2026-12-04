<script>
	import { getAllContexts, setContext } from 'svelte';
	console.log('keys 1.1.0.1 0 ' + [...getAllContexts().keys()].join(','));
	setContext('a', 5);
	console.log('keys 1.1.0.1 2 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m1.1.0.1"></i>
