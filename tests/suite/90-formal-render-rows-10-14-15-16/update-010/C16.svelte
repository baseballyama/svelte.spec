<script>
	import { getAllContexts, onMount } from 'svelte';
	onMount(() => {
		console.log('run 1.1.1 0');
	});
	$effect.pre(() => {
		console.log('init 1.1.1 1');
	});
	console.log('keys 1.1.1 2 ' + [...getAllContexts().keys()].join(','));
	console.log('init 1.1.1 3');
	$effect.pre(() => {
		console.log('init 1.1.1 4');
	});
</script>

<i id="m1.1.1"></i>
