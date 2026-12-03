<script>
	import { getAllContexts, getContext, onMount } from 'svelte';
	console.log('keys 0.0.0.0.0 0 ' + [...getAllContexts().keys()].join(','));
	console.log('got 0.0.0.0.0 1 ' + String(getContext('c')));
	onMount(() => {
		console.log('run 0.0.0.0.0 2');
	});
	onMount(() => {
		console.log('run 0.0.0.0.0 3');
	});
	console.log('got 0.0.0.0.0 4 ' + String(getContext('a')));
	$effect(() => {
		console.log('run 0.0.0.0.0 5');
		return () => console.log('teardown 0.0.0.0.0 5 ' + (document.getElementById('m0.0.0.0.0') !== null));
	});
</script>

<i id="m0.0.0.0.0"></i>
