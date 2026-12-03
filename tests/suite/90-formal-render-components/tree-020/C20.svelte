<script>
	import { getAllContexts, onDestroy, onMount, setContext } from 'svelte';
	onDestroy(() => console.log('teardown 0.2.0.1.0.0 0 ' + (document.getElementById('m0.2.0.1.0.0') !== null)));
	onMount(() => {
		console.log('run 0.2.0.1.0.0 1');
	});
	setContext('c', 5);
	console.log('keys 0.2.0.1.0.0 3 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m0.2.0.1.0.0"></i>
