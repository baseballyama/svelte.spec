<script>
	import { getAllContexts, onMount } from 'svelte';
	console.log('keys 0.1.1.0.0 0 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 0.1.1.0.0 1');
	});
</script>

<i id="m0.1.1.0.0"></i>
