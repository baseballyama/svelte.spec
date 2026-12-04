<script>
	import { getAllContexts, onMount, setContext } from 'svelte';
	setContext('b', 3);
	onMount(() => {
		console.log('run 0.1.0.0 1');
		return () => console.log('teardown 0.1.0.0 1 ' + (document.getElementById('m0.1.0.0') !== null));
	});
	console.log('keys 0.1.0.0 2 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 0.1.0.0 3');
	});
</script>

<i id="m0.1.0.0"></i>
