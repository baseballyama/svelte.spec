<script>
	import { getAllContexts, onMount } from 'svelte';
	console.log('keys 1.0.0.2 0 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 1.0.0.2 1');
	});
	onMount(() => {
		console.log('run 1.0.0.2 2');
	});
</script>

<i id="m1.0.0.2"></i>
