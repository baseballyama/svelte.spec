<script>
	import { getAllContexts, hasContext, onDestroy, onMount } from 'svelte';
	console.log('had 0.0.0.1 0 ' + hasContext('a'));
	$effect.pre(() => {
		console.log('init 0.0.0.1 1');
	});
	onMount(() => {
		console.log('run 0.0.0.1 2');
	});
	$effect(() => {
		console.log('run 0.0.0.1 3');
	});
	console.log('keys 0.0.0.1 4 ' + [...getAllContexts().keys()].join(','));
	onDestroy(() => console.log('teardown 0.0.0.1 5 ' + (document.getElementById('m0.0.0.1') !== null)));
</script>

<i id="m0.0.0.1"></i>
