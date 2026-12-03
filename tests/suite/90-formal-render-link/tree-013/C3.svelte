<script>
	import { getAllContexts, onMount, setContext } from 'svelte';
	onMount(() => {
		console.log('run 0.0.0 0');
		return () => console.log('teardown 0.0.0 0 ' + (document.getElementById('m0.0.0') !== null));
	});
	setContext('b', 4);
	setContext('b', 1);
	console.log('keys 0.0.0 3 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m0.0.0"></i>
