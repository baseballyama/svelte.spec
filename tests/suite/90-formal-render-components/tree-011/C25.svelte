<script>
	import { getAllContexts, onMount, setContext } from 'svelte';
	onMount(() => {
		console.log('run 2.0.0.1 0');
		return () => console.log('teardown 2.0.0.1 0 ' + (document.getElementById('m2.0.0.1') !== null));
	});
	setContext('a', 9);
	console.log('keys 2.0.0.1 2 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 2.0.0.1 3');
		return () => console.log('teardown 2.0.0.1 3 ' + (document.getElementById('m2.0.0.1') !== null));
	});
	$effect(() => {
		console.log('run 2.0.0.1 4');
		return () => console.log('teardown 2.0.0.1 4 ' + (document.getElementById('m2.0.0.1') !== null));
	});
</script>

<i id="m2.0.0.1"></i>
