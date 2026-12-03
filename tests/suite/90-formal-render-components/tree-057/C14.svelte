<script>
	import { getAllContexts, getContext, onMount } from 'svelte';
	console.log('got 1.0.0.0 0 ' + String(getContext('b')));
	onMount(() => {
		console.log('run 1.0.0.0 1');
	});
	console.log('keys 1.0.0.0 2 ' + [...getAllContexts().keys()].join(','));
	$effect(() => {
		console.log('run 1.0.0.0 3');
	});
	onMount(() => {
		console.log('run 1.0.0.0 4');
	});
	$effect(() => {
		console.log('run 1.0.0.0 5');
		return () => console.log('teardown 1.0.0.0 5 ' + (document.getElementById('m1.0.0.0') !== null));
	});
</script>

<i id="m1.0.0.0"></i>
