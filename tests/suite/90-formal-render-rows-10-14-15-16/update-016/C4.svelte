<script>
	import { getAllContexts, getContext, onMount } from 'svelte';
	onMount(() => {
		console.log('run 0.0.0.1 0');
	});
	console.log('keys 0.0.0.1 1 ' + [...getAllContexts().keys()].join(','));
	console.log('got 0.0.0.1 2 ' + String(getContext('a')));
	console.log('keys 0.0.0.1 3 ' + [...getAllContexts().keys()].join(','));
	$effect(() => {
		console.log('run 0.0.0.1 4');
		return () => console.log('teardown 0.0.0.1 4 ' + (document.getElementById('m0.0.0.1') !== null));
	});
</script>

<i id="m0.0.0.1"></i>
