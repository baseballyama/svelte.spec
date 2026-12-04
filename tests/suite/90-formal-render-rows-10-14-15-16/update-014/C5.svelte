<script>
	import { getAllContexts, setContext } from 'svelte';
	setContext('a', 6);
	console.log('init 0.0.1.0 1');
	console.log('keys 0.0.1.0 2 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m0.0.1.0"></i>
