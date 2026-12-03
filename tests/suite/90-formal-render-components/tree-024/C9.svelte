<script>
	import { getAllContexts, getContext } from 'svelte';
	console.log('got 1.0.1 0 ' + String(getContext('a')));
	console.log('keys 1.0.1 1 ' + [...getAllContexts().keys()].join(','));
	console.log('got 1.0.1 2 ' + String(getContext('b')));
	console.log('got 1.0.1 3 ' + String(getContext('a')));
</script>

<i id="m1.0.1"></i>
