<script>
	import { getAllContexts } from 'svelte';
	console.log('init 1.0.0.1 0');
	console.log('keys 1.0.0.1 1 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m1.0.0.1"></i>
