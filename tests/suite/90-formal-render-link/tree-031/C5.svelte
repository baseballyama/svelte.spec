<script>
	import { getAllContexts, onMount, setContext } from 'svelte';
	onMount(() => {
		console.log('run 1.0.0.0.0.0 0');
	});
	setContext('a', 3);
	console.log('keys 1.0.0.0.0.0 2 ' + [...getAllContexts().keys()].join(','));
	$effect(() => {
		console.log('run 1.0.0.0.0.0 3');
		return () => console.log('teardown 1.0.0.0.0.0 3 ' + (document.getElementById('m1.0.0.0.0.0') !== null));
	});
</script>

<i id="m1.0.0.0.0.0"></i>
