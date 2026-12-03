<script>
	import { getAllContexts, getContext, onMount } from 'svelte';
	console.log('keys 2.0.0 0 ' + [...getAllContexts().keys()].join(','));
	console.log('got 2.0.0 1 ' + String(getContext('a')));
	onMount(() => {
		console.log('run 2.0.0 2');
	});
	$effect(() => {
		console.log('run 2.0.0 3');
	});
	onMount(() => {
		console.log('run 2.0.0 4');
		return () => console.log('teardown 2.0.0 4 ' + (document.getElementById('m2.0.0') !== null));
	});
</script>

<i id="m2.0.0"></i>
