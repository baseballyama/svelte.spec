<script>
	import { getAllContexts, onMount } from 'svelte';
	console.log('keys 0.1.0.0.1.0 0 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 0.1.0.0.1.0 1');
		return () => console.log('teardown 0.1.0.0.1.0 1 ' + (document.getElementById('m0.1.0.0.1.0') !== null));
	});
	$effect(() => {
		console.log('run 0.1.0.0.1.0 2');
	});
	$effect(() => {
		console.log('run 0.1.0.0.1.0 3');
		return () => console.log('teardown 0.1.0.0.1.0 3 ' + (document.getElementById('m0.1.0.0.1.0') !== null));
	});
</script>

<i id="m0.1.0.0.1.0"></i>
