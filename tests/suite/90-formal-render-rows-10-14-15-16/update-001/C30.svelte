<script>
	import { getAllContexts, getContext, hasContext, onDestroy, onMount, setContext } from 'svelte';
	console.log('got 2.1.0.1.1 0 ' + String(getContext('c')));
	console.log('had 2.1.0.1.1 1 ' + hasContext('c'));
	console.log('keys 2.1.0.1.1 2 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 2.1.0.1.1 3');
		return () => console.log('teardown 2.1.0.1.1 3 ' + (document.getElementById('m2.1.0.1.1') !== null));
	});
	setContext('b', 1);
	onDestroy(() => console.log('teardown 2.1.0.1.1 5 ' + (document.getElementById('m2.1.0.1.1') !== null)));
</script>

<i id="m2.1.0.1.1"></i>
