<script>
	import { getAllContexts, getContext, onDestroy, onMount, setContext } from 'svelte';
	console.log('keys 0.0.0.2.1.1 0 ' + [...getAllContexts().keys()].join(','));
	onDestroy(() => console.log('teardown 0.0.0.2.1.1 1 ' + (document.getElementById('m0.0.0.2.1.1') !== null)));
	setContext('a', 8);
	console.log('got 0.0.0.2.1.1 3 ' + String(getContext('c')));
	console.log('got 0.0.0.2.1.1 4 ' + String(getContext('a')));
	onMount(() => {
		console.log('run 0.0.0.2.1.1 5');
		return () => console.log('teardown 0.0.0.2.1.1 5 ' + (document.getElementById('m0.0.0.2.1.1') !== null));
	});
</script>

<i id="m0.0.0.2.1.1"></i>
