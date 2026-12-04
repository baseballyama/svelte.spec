<script>
	import { getAllContexts, onDestroy, onMount, setContext } from 'svelte';
	onDestroy(() => console.log('teardown 0.2.1.0 0 ' + (document.getElementById('m0.2.1.0') !== null)));
	onMount(() => {
		console.log('run 0.2.1.0 1');
	});
	setContext('c', 3);
	$effect.pre(() => {
		console.log('init 0.2.1.0 3');
	});
	console.log('keys 0.2.1.0 4 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m0.2.1.0"></i>
