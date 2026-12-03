<script>
	import { getAllContexts, onMount, setContext } from 'svelte';
	console.log('keys 0.0.1.1 0 ' + [...getAllContexts().keys()].join(','));
	setContext('b', 6);
	onMount(() => {
		console.log('run 0.0.1.1 2');
		return () => console.log('teardown 0.0.1.1 2 ' + (document.getElementById('m0.0.1.1') !== null));
	});
	console.log('init 0.0.1.1 3');
</script>

<i id="m0.0.1.1"></i>
