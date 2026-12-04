<script>
	import { getAllContexts, onMount, setContext } from 'svelte';
	console.log('keys 1.0.0.1.1 0 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 1.0.0.1.1 1');
		return () => console.log('teardown 1.0.0.1.1 1 ' + (document.getElementById('m1.0.0.1.1') !== null));
	});
	setContext('c', 7);
	console.log('init 1.0.0.1.1 3');
	console.log('init 1.0.0.1.1 4');
</script>

<i id="m1.0.0.1.1"></i>
