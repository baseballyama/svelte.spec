<script>
	import { getAllContexts, onDestroy, onMount, setContext } from 'svelte';
	onDestroy(() => console.log('teardown 1.0.0 0 ' + (document.getElementById('m1.0.0') !== null)));
	setContext('c', 1);
	console.log('init 1.0.0 2');
	onMount(() => {
		console.log('run 1.0.0 3');
		return () => console.log('teardown 1.0.0 3 ' + (document.getElementById('m1.0.0') !== null));
	});
	console.log('keys 1.0.0 4 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m1.0.0"></i>
