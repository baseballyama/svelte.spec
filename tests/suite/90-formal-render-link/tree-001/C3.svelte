<script>
	import { getAllContexts, onMount, setContext } from 'svelte';
	console.log('keys 0.0.0 0 ' + [...getAllContexts().keys()].join(','));
	setContext('b', 4);
	console.log('init 0.0.0 2');
	onMount(() => {
		console.log('run 0.0.0 3');
		return () => console.log('teardown 0.0.0 3 ' + (document.getElementById('m0.0.0') !== null));
	});
</script>

<i id="m0.0.0"></i>
