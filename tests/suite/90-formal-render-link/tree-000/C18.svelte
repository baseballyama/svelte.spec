<script>
	import { getAllContexts, getContext } from 'svelte';
	console.log('keys 1.0.0.2.1 0 ' + [...getAllContexts().keys()].join(','));
	console.log('got 1.0.0.2.1 1 ' + String(getContext('c')));
	console.log('keys 1.0.0.2.1 2 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m1.0.0.2.1"></i>
