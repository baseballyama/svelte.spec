<script>
	import { getAllContexts, getContext, onDestroy, onMount } from 'svelte';
	console.log('keys 2.1.0.0.0 0 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 2.1.0.0.0 1');
	});
	console.log('got 2.1.0.0.0 2 ' + String(getContext('b')));
	$effect(() => {
		console.log('run 2.1.0.0.0 3');
		return () => console.log('teardown 2.1.0.0.0 3 ' + (document.getElementById('m2.1.0.0.0') !== null));
	});
	$effect.pre(() => {
		console.log('init 2.1.0.0.0 4');
	});
	onDestroy(() => console.log('teardown 2.1.0.0.0 5 ' + (document.getElementById('m2.1.0.0.0') !== null)));
</script>

<i id="m2.1.0.0.0"></i>
