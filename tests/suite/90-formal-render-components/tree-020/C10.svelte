<script>
	import { getAllContexts, getContext, onMount, setContext } from 'svelte';
	console.log('got 0.1.0.0.0 0 ' + String(getContext('c')));
	setContext('a', 9);
	$effect(() => {
		console.log('run 0.1.0.0.0 2');
	});
	onMount(() => {
		console.log('run 0.1.0.0.0 3');
		return () => console.log('teardown 0.1.0.0.0 3 ' + (document.getElementById('m0.1.0.0.0') !== null));
	});
	console.log('keys 0.1.0.0.0 4 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m0.1.0.0.0"></i>
