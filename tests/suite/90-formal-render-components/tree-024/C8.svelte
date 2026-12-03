<script>
	import { getAllContexts, getContext, setContext } from 'svelte';
	console.log('keys 1.0.0 0 ' + [...getAllContexts().keys()].join(','));
	console.log('got 1.0.0 1 ' + String(getContext('b')));
	console.log('got 1.0.0 2 ' + String(getContext('c')));
	console.log('got 1.0.0 3 ' + String(getContext('c')));
	setContext('c', 7);
</script>

<i id="m1.0.0"></i>
