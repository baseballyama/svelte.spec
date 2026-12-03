<script>
	import { getAllContexts, onMount } from 'svelte';
	console.log('keys 0.2.0.1 0 ' + [...getAllContexts().keys()].join(','));
	$effect(() => {
		console.log('run 0.2.0.1 1');
		return () => console.log('teardown 0.2.0.1 1 ' + (document.getElementById('m0.2.0.1') !== null));
	});
	$effect.pre(() => {
		console.log('init 0.2.0.1 2');
	});
	onMount(() => {
		console.log('run 0.2.0.1 3');
	});
	onMount(() => {
		console.log('run 0.2.0.1 4');
		return () => console.log('teardown 0.2.0.1 4 ' + (document.getElementById('m0.2.0.1') !== null));
	});
</script>

<i id="m0.2.0.1"></i>
