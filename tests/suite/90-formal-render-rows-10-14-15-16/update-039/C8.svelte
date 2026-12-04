<script>
	import { getAllContexts, onDestroy, onMount } from 'svelte';
	$effect.pre(() => {
		console.log('init 0.1.1.0.0 0');
	});
	onMount(() => {
		console.log('run 0.1.1.0.0 1');
	});
	onDestroy(() => console.log('teardown 0.1.1.0.0 2 ' + (document.getElementById('m0.1.1.0.0') !== null)));
	console.log('keys 0.1.1.0.0 3 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m0.1.1.0.0"></i>
