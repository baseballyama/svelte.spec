<script>
	import { getAllContexts, getContext, onMount, setContext } from 'svelte';
	onMount(() => {
		console.log('run 1.0.1.1.0 0');
	});
	setContext('c', 1);
	console.log('got 1.0.1.1.0 2 ' + String(getContext('c')));
	console.log('keys 1.0.1.1.0 3 ' + [...getAllContexts().keys()].join(','));
	$effect(() => {
		console.log('run 1.0.1.1.0 4');
		return () => console.log('teardown 1.0.1.1.0 4 ' + (document.getElementById('m1.0.1.1.0') !== null));
	});
</script>

<i id="m1.0.1.1.0"></i>
