<script>
	import { getAllContexts, getContext } from 'svelte';
	console.log('keys 0.0.1.0.1 0 ' + [...getAllContexts().keys()].join(','));
	console.log('got 0.0.1.0.1 1 ' + String(getContext('a')));
	console.log('keys 0.0.1.0.1 2 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m0.0.1.0.1"></i>
