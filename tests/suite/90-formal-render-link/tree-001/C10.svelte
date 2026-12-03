<script>
	import { getAllContexts, getContext } from 'svelte';
	console.log('keys 0.1.0.1.0 0 ' + [...getAllContexts().keys()].join(','));
	console.log('got 0.1.0.1.0 1 ' + String(getContext('c')));
	console.log('keys 0.1.0.1.0 2 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m0.1.0.1.0"></i>
