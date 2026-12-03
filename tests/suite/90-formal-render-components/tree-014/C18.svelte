<script>
	import { getAllContexts, onMount, setContext } from 'svelte';
	setContext('c', 8);
	setContext('a', 4);
	console.log('keys 1.0.0.2 2 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 1.0.0.2 3');
		return () => console.log('teardown 1.0.0.2 3 ' + (document.getElementById('m1.0.0.2') !== null));
	});
</script>

<i id="m1.0.0.2"></i>
