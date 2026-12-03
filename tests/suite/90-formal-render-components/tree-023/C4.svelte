<script>
	import { getAllContexts, getContext, setContext } from 'svelte';
	console.log('init 0.0.0.0.1 0');
	console.log('got 0.0.0.0.1 1 ' + String(getContext('a')));
	console.log('keys 0.0.0.0.1 2 ' + [...getAllContexts().keys()].join(','));
	console.log('keys 0.0.0.0.1 3 ' + [...getAllContexts().keys()].join(','));
	setContext('c', 7);
</script>

<i id="m0.0.0.0.1"></i>
