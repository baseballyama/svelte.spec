<script>
	import { getAllContexts, onMount } from 'svelte';
	onMount(() => {
		console.log('run 1.0.1.1.1 0');
	});
	console.log('keys 1.0.1.1.1 1 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 1.0.1.1.1 2');
		return () => console.log('teardown 1.0.1.1.1 2 ' + (document.getElementById('m1.0.1.1.1') !== null));
	});
</script>

<i id="m1.0.1.1.1"></i>
