<script>
	import { getAllContexts, getContext, onDestroy, onMount, setContext } from 'svelte';
	console.log('keys 0.1.1.1.0 0 ' + [...getAllContexts().keys()].join(','));
	console.log('got 0.1.1.1.0 1 ' + String(getContext('c')));
	onMount(() => {
		console.log('run 0.1.1.1.0 2');
		return () => console.log('teardown 0.1.1.1.0 2 ' + (document.getElementById('m0.1.1.1.0') !== null));
	});
	onDestroy(() => console.log('teardown 0.1.1.1.0 3 ' + (document.getElementById('m0.1.1.1.0') !== null)));
	setContext('c', 5);
	onDestroy(() => console.log('teardown 0.1.1.1.0 5 ' + (document.getElementById('m0.1.1.1.0') !== null)));
</script>

<i id="m0.1.1.1.0"></i>
