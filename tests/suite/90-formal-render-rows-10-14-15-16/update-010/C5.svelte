<script>
	import { getAllContexts, getContext, onDestroy, onMount } from 'svelte';
	console.log('got 0.0.1.0.0 0 ' + String(getContext('c')));
	onDestroy(() => console.log('teardown 0.0.1.0.0 1 ' + (document.getElementById('m0.0.1.0.0') !== null)));
	onMount(() => {
		console.log('run 0.0.1.0.0 2');
	});
	console.log('keys 0.0.1.0.0 3 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m0.0.1.0.0"></i>
