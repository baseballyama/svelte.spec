<script>
	import { getAllContexts, getContext, hasContext, onMount } from 'svelte';
	$effect(() => {
		console.log('run 0.1.0.1 0');
	});
	console.log('keys 0.1.0.1 1 ' + [...getAllContexts().keys()].join(','));
	console.log('got 0.1.0.1 2 ' + String(getContext('b')));
	console.log('had 0.1.0.1 3 ' + hasContext('c'));
	onMount(() => {
		console.log('run 0.1.0.1 4');
		return () => console.log('teardown 0.1.0.1 4 ' + (document.getElementById('m0.1.0.1') !== null));
	});
	$effect(() => {
		console.log('run 0.1.0.1 5');
		return () => console.log('teardown 0.1.0.1 5 ' + (document.getElementById('m0.1.0.1') !== null));
	});
</script>

<i id="m0.1.0.1"></i>
