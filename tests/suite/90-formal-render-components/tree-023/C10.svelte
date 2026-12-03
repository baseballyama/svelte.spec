<script>
	import { getAllContexts, getContext, onDestroy, onMount } from 'svelte';
	console.log('keys 0.0.1.0.2 0 ' + [...getAllContexts().keys()].join(','));
	console.log('keys 0.0.1.0.2 1 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 0.0.1.0.2 2');
	});
	console.log('got 0.0.1.0.2 3 ' + String(getContext('c')));
	onDestroy(() => console.log('teardown 0.0.1.0.2 4 ' + (document.getElementById('m0.0.1.0.2') !== null)));
</script>

<i id="m0.0.1.0.2"></i>
