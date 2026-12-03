<script>
	import { getAllContexts, getContext } from 'svelte';
	console.log('got 2.1.0.1 0 ' + String(getContext('b')));
	console.log('init 2.1.0.1 1');
	console.log('got 2.1.0.1 2 ' + String(getContext('c')));
	console.log('keys 2.1.0.1 3 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m2.1.0.1"></i>
