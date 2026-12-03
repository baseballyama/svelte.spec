<script>
	import { getAllContexts, getContext } from 'svelte';
	console.log('keys 1.0.0.1.0 0 ' + [...getAllContexts().keys()].join(','));
	console.log('init 1.0.0.1.0 1');
	console.log('got 1.0.0.1.0 2 ' + String(getContext('b')));
</script>

<i id="m1.0.0.1.0"></i>
