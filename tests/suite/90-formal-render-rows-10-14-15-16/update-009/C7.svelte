<script>
	import { getAllContexts, onDestroy, onMount } from 'svelte';
	console.log('keys 0.1.0.1 0 ' + [...getAllContexts().keys()].join(','));
	$effect(() => {
		console.log('run 0.1.0.1 1');
		return () => console.log('teardown 0.1.0.1 1 ' + (document.getElementById('m0.1.0.1') !== null));
	});
	$effect.pre(() => {
		console.log('init 0.1.0.1 2');
	});
	onDestroy(() => console.log('teardown 0.1.0.1 3 ' + (document.getElementById('m0.1.0.1') !== null)));
	onMount(() => {
		console.log('run 0.1.0.1 4');
		return () => console.log('teardown 0.1.0.1 4 ' + (document.getElementById('m0.1.0.1') !== null));
	});
</script>

<i id="m0.1.0.1"></i>
