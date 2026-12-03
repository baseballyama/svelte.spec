<script>
	import { getAllContexts, onMount } from 'svelte';
	console.log('keys 0.0.1.1.0.1 0 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 0.0.1.1.0.1 1');
	});
	$effect(() => {
		console.log('run 0.0.1.1.0.1 2');
		return () => console.log('teardown 0.0.1.1.0.1 2 ' + (document.getElementById('m0.0.1.1.0.1') !== null));
	});
	onMount(() => {
		console.log('run 0.0.1.1.0.1 3');
		return () => console.log('teardown 0.0.1.1.0.1 3 ' + (document.getElementById('m0.0.1.1.0.1') !== null));
	});
</script>

<i id="m0.0.1.1.0.1"></i>
