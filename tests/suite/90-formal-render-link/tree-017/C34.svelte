<script>
	import { getAllContexts, getContext } from 'svelte';
	console.log('got 2.2.1.1.1 0 ' + String(getContext('a')));
	console.log('keys 2.2.1.1.1 1 ' + [...getAllContexts().keys()].join(','));
	console.log('got 2.2.1.1.1 2 ' + String(getContext('a')));
	console.log('got 2.2.1.1.1 3 ' + String(getContext('c')));
</script>

<i id="m2.2.1.1.1"></i>
