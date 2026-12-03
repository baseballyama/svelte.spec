<script>
	import { getAllContexts, hasContext, onMount } from 'svelte';
	console.log('had 2.1.0.1 0 ' + hasContext('a'));
	onMount(() => {
		console.log('run 2.1.0.1 1');
	});
	$effect(() => {
		console.log('run 2.1.0.1 2');
	});
	console.log('keys 2.1.0.1 3 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 2.1.0.1 4');
		return () => console.log('teardown 2.1.0.1 4 ' + (document.getElementById('m2.1.0.1') !== null));
	});
	$effect(() => {
		console.log('run 2.1.0.1 5');
		return () => console.log('teardown 2.1.0.1 5 ' + (document.getElementById('m2.1.0.1') !== null));
	});
</script>

<i id="m2.1.0.1"></i>
