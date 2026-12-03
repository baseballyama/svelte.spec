<script>
	import { getAllContexts, getContext } from 'svelte';
	console.log('keys 0.2.0 0 ' + [...getAllContexts().keys()].join(','));
	console.log('got 0.2.0 1 ' + String(getContext('a')));
</script>

<i id="m0.2.0"></i>
