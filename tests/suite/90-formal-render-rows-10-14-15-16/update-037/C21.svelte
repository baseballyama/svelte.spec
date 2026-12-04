<script>
	import { getAllContexts, hasContext, onDestroy, onMount } from 'svelte';
	console.log('had 1.1.0.1.1 0 ' + hasContext('a'));
	onMount(() => {
		console.log('run 1.1.0.1.1 1');
		return () => console.log('teardown 1.1.0.1.1 1 ' + (document.getElementById('m1.1.0.1.1') !== null));
	});
	console.log('keys 1.1.0.1.1 2 ' + [...getAllContexts().keys()].join(','));
	onDestroy(() => console.log('teardown 1.1.0.1.1 3 ' + (document.getElementById('m1.1.0.1.1') !== null)));
	onMount(() => {
		console.log('run 1.1.0.1.1 4');
	});
</script>

<i id="m1.1.0.1.1"></i>
