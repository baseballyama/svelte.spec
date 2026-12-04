<script>
	import { getAllContexts, onMount } from 'svelte';
	console.log('keys 0.0.1.0 0 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 0.0.1.0 1');
	});
	$effect(() => {
		console.log('run 0.0.1.0 2');
		return () => console.log('teardown 0.0.1.0 2 ' + (document.getElementById('m0.0.1.0') !== null));
	});
	onMount(() => {
		console.log('run 0.0.1.0 3');
	});
	onMount(() => {
		console.log('run 0.0.1.0 4');
	});
</script>

<i id="m0.0.1.0"></i>
