<script>
	import { getAllContexts, getContext, onDestroy, onMount } from 'svelte';
	console.log('keys 1.0.0.1.2 0 ' + [...getAllContexts().keys()].join(','));
	console.log('got 1.0.0.1.2 1 ' + String(getContext('c')));
	onDestroy(() => console.log('teardown 1.0.0.1.2 2 ' + (document.getElementById('m1.0.0.1.2') !== null)));
	console.log('init 1.0.0.1.2 3');
	onMount(() => {
		console.log('run 1.0.0.1.2 4');
		return () => console.log('teardown 1.0.0.1.2 4 ' + (document.getElementById('m1.0.0.1.2') !== null));
	});
</script>

<i id="m1.0.0.1.2"></i>
