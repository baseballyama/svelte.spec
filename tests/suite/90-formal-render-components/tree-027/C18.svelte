<script>
	import { getAllContexts, getContext, setContext } from 'svelte';
	console.log('got 1.1.0.1.0 0 ' + String(getContext('b')));
	console.log('init 1.1.0.1.0 1');
	console.log('keys 1.1.0.1.0 2 ' + [...getAllContexts().keys()].join(','));
	setContext('c', 9);
	setContext('c', 6);
</script>

<i id="m1.1.0.1.0"></i>
