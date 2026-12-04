<script>
	import { getAllContexts, getContext } from 'svelte';
	console.log('got 1.2.0 0 ' + String(getContext('b')));
	console.log('keys 1.2.0 1 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m1.2.0"></i>
