<script>
	import { getAllContexts, hasContext, onDestroy, onMount } from 'svelte';
	console.log('had 1.1.1.2 0 ' + hasContext('a'));
	console.log('had 1.1.1.2 1 ' + hasContext('c'));
	onMount(() => {
		console.log('run 1.1.1.2 2');
		return () => console.log('teardown 1.1.1.2 2 ' + (document.getElementById('m1.1.1.2') !== null));
	});
	onDestroy(() => console.log('teardown 1.1.1.2 3 ' + (document.getElementById('m1.1.1.2') !== null)));
	console.log('keys 1.1.1.2 4 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 1.1.1.2 5');
		return () => console.log('teardown 1.1.1.2 5 ' + (document.getElementById('m1.1.1.2') !== null));
	});
</script>

<i id="m1.1.1.2"></i>
