<script>
	import { getAllContexts, onMount } from 'svelte';
	console.log('keys 0.1.0.0.0.1 0 ' + [...getAllContexts().keys()].join(','));
	console.log('init 0.1.0.0.0.1 1');
	onMount(() => {
		console.log('run 0.1.0.0.0.1 2');
	});
	$effect.pre(() => {
		console.log('init 0.1.0.0.0.1 3');
	});
	$effect(() => {
		console.log('run 0.1.0.0.0.1 4');
		return () => console.log('teardown 0.1.0.0.0.1 4 ' + (document.getElementById('m0.1.0.0.0.1') !== null));
	});
</script>

<i id="m0.1.0.0.0.1"></i>
