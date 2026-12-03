<script>
	import { getAllContexts, hasContext, onMount } from 'svelte';
	$effect(() => {
		console.log('run 1.1 0');
		return () => console.log('teardown 1.1 0 ' + (document.getElementById('m1.1') !== null));
	});
	console.log('had 1.1 1 ' + hasContext('a'));
	onMount(() => {
		console.log('run 1.1 2');
	});
	onMount(() => {
		console.log('run 1.1 3');
	});
	console.log('keys 1.1 4 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 1.1 5');
		return () => console.log('teardown 1.1 5 ' + (document.getElementById('m1.1') !== null));
	});
</script>

<i id="m1.1"></i>
