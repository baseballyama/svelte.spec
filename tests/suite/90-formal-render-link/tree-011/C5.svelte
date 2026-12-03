<script>
	import { getAllContexts, onMount } from 'svelte';
	$effect(() => {
		console.log('run 1.0.0.1 0');
	});
	console.log('keys 1.0.0.1 1 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 1.0.0.1 2');
	});
	onMount(() => {
		console.log('run 1.0.0.1 3');
		return () => console.log('teardown 1.0.0.1 3 ' + (document.getElementById('m1.0.0.1') !== null));
	});
</script>

<i id="m1.0.0.1"></i>
