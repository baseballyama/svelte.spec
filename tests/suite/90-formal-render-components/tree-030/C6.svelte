<script>
	import { getAllContexts, getContext } from 'svelte';
	console.log('keys 0.0.0.1.0.2 0 ' + [...getAllContexts().keys()].join(','));
	console.log('got 0.0.0.1.0.2 1 ' + String(getContext('b')));
	console.log('keys 0.0.0.1.0.2 2 ' + [...getAllContexts().keys()].join(','));
	console.log('init 0.0.0.1.0.2 3');
</script>

<i id="m0.0.0.1.0.2"></i>
