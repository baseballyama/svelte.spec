<script>
	import { getAllContexts, onDestroy, onMount } from 'svelte';
	onDestroy(() => console.log('teardown 0.1.0.0.1.1 0 ' + (document.getElementById('m0.1.0.0.1.1') !== null)));
	console.log('keys 0.1.0.0.1.1 1 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 0.1.0.0.1.1 2');
		return () => console.log('teardown 0.1.0.0.1.1 2 ' + (document.getElementById('m0.1.0.0.1.1') !== null));
	});
	onDestroy(() => console.log('teardown 0.1.0.0.1.1 3 ' + (document.getElementById('m0.1.0.0.1.1') !== null)));
</script>

<i id="m0.1.0.0.1.1"></i>
