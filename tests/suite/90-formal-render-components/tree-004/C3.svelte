<script>
	import { getAllContexts, setContext } from 'svelte';
	setContext('c', 9);
	console.log('keys 0.0.0.1 1 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m0.0.0.1"></i>
