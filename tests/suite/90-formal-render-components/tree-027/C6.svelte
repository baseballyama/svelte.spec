<script>
	import { getAllContexts, getContext, onDestroy, onMount } from 'svelte';
	onMount(() => {
		console.log('run 0.0.1.0 0');
	});
	console.log('got 0.0.1.0 1 ' + String(getContext('b')));
	console.log('keys 0.0.1.0 2 ' + [...getAllContexts().keys()].join(','));
	onDestroy(() => console.log('teardown 0.0.1.0 3 ' + (document.getElementById('m0.0.1.0') !== null)));
	onDestroy(() => console.log('teardown 0.0.1.0 4 ' + (document.getElementById('m0.0.1.0') !== null)));
</script>

<i id="m0.0.1.0"></i>
