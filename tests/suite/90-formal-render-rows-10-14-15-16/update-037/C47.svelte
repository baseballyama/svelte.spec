<script>
	import { getAllContexts, hasContext, onMount } from 'svelte';
	onMount(() => {
		console.log('run 2.2.0.0 0');
	});
	console.log('keys 2.2.0.0 1 ' + [...getAllContexts().keys()].join(','));
	console.log('had 2.2.0.0 2 ' + hasContext('a'));
</script>

<i id="m2.2.0.0"></i>
