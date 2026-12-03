<script>
	import { getAllContexts, setContext } from 'svelte';
	setContext('b', 3);
	console.log('keys 0.0.0 1 ' + [...getAllContexts().keys()].join(','));
	console.log('init 0.0.0 2');
</script>

<i id="m0.0.0"></i>
