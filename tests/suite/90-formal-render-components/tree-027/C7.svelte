<script>
	import { getAllContexts, onMount } from 'svelte';
	console.log('init 0.0.1.1 0');
	console.log('keys 0.0.1.1 1 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 0.0.1.1 2');
		return () => console.log('teardown 0.0.1.1 2 ' + (document.getElementById('m0.0.1.1') !== null));
	});
	onMount(() => {
		console.log('run 0.0.1.1 3');
	});
</script>

<i id="m0.0.1.1"></i>
