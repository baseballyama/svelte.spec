<script>
	import { getAllContexts, onMount } from 'svelte';
	$effect.pre(() => {
		console.log('init 1.1.0.0.1.0 0');
	});
	onMount(() => {
		console.log('run 1.1.0.0.1.0 1');
	});
	console.log('init 1.1.0.0.1.0 2');
	console.log('keys 1.1.0.0.1.0 3 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m1.1.0.0.1.0"></i>
