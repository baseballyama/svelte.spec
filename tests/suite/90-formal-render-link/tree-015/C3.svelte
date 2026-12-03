<script>
	import { getAllContexts, getContext, onMount } from 'svelte';
	console.log('init 0.0.0.0.0 0');
	$effect(() => {
		console.log('run 0.0.0.0.0 1');
		return () => console.log('teardown 0.0.0.0.0 1 ' + (document.getElementById('m0.0.0.0.0') !== null));
	});
	$effect(() => {
		console.log('run 0.0.0.0.0 2');
	});
	console.log('keys 0.0.0.0.0 3 ' + [...getAllContexts().keys()].join(','));
	console.log('got 0.0.0.0.0 4 ' + String(getContext('b')));
	onMount(() => {
		console.log('run 0.0.0.0.0 5');
		return () => console.log('teardown 0.0.0.0.0 5 ' + (document.getElementById('m0.0.0.0.0') !== null));
	});
</script>

<i id="m0.0.0.0.0"></i>
