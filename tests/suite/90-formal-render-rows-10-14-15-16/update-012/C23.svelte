<script>
	import { getAllContexts, onMount } from 'svelte';
	$effect(() => {
		console.log('run 0.2.0.2 0');
	});
	onMount(() => {
		console.log('run 0.2.0.2 1');
	});
	onMount(() => {
		console.log('run 0.2.0.2 2');
		return () => console.log('teardown 0.2.0.2 2 ' + (document.getElementById('m0.2.0.2') !== null));
	});
	console.log('keys 0.2.0.2 3 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 0.2.0.2 4');
		return () => console.log('teardown 0.2.0.2 4 ' + (document.getElementById('m0.2.0.2') !== null));
	});
</script>

<i id="m0.2.0.2"></i>
