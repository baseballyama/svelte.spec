<script>
	import { getAllContexts, getContext } from 'svelte';
	console.log('got 0.2.1.1.1.2 0 ' + String(getContext('b')));
	console.log('keys 0.2.1.1.1.2 1 ' + [...getAllContexts().keys()].join(','));
	console.log('got 0.2.1.1.1.2 2 ' + String(getContext('a')));
	console.log('got 0.2.1.1.1.2 3 ' + String(getContext('c')));
	console.log('init 0.2.1.1.1.2 4');
</script>

<i id="m0.2.1.1.1.2"></i>
