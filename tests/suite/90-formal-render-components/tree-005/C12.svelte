<script>
	import { getAllContexts, setContext } from 'svelte';
	console.log('keys 1.1.0.1.0 0 ' + [...getAllContexts().keys()].join(','));
	setContext('b', 3);
</script>

<i id="m1.1.0.1.0"></i>
