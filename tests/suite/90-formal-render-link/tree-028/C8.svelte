<script>
	import { getAllContexts, onMount } from 'svelte';
	onMount(() => {
		console.log('run 1.1.0.1.1.0 0');
	});
	console.log('keys 1.1.0.1.1.0 1 ' + [...getAllContexts().keys()].join(','));
	console.log('keys 1.1.0.1.1.0 2 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m1.1.0.1.1.0"></i>
