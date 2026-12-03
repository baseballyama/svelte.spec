<script>
	import { getAllContexts, setContext } from 'svelte';
	console.log('keys 0.1.0.0 0 ' + [...getAllContexts().keys()].join(','));
	setContext('a', 7);
</script>

<i id="m0.1.0.0"></i>
