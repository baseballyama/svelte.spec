<script>
	import { getAllContexts, onMount } from 'svelte';
	$effect.pre(() => {
		console.log('init 2.0.1.0 0');
	});
	console.log('keys 2.0.1.0 1 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 2.0.1.0 2');
	});
</script>

<i id="m2.0.1.0"></i>
