<script>
	import { getAllContexts, setContext } from 'svelte';
	console.log('keys 0 0 ' + [...getAllContexts().keys()].join(','));
	setContext('b', 8);
</script>

<i id="m0"></i>
