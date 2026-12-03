<script>
	import { getAllContexts, getContext } from 'svelte';
	console.log('got 2 0 ' + String(getContext('c')));
	console.log('got 2 1 ' + String(getContext('c')));
	console.log('keys 2 2 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m2"></i>
