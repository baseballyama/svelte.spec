<script>
	import { getAllContexts } from 'svelte';
	console.log('keys 1.0 0 ' + [...getAllContexts().keys()].join(','));
	console.log('keys 1.0 1 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m1.0"></i>
