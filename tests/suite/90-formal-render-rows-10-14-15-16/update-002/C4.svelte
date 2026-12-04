<script>
	import { getAllContexts, onMount } from 'svelte';
	console.log('keys 1.1.0 0 ' + [...getAllContexts().keys()].join(','));
	$effect(() => {
		console.log('run 1.1.0 1');
		return () => console.log('teardown 1.1.0 1 ' + (document.getElementById('m1.1.0') !== null));
	});
	console.log('keys 1.1.0 2 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 1.1.0 3');
	});
</script>

<i id="m1.1.0"></i>
