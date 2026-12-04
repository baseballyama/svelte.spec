<script>
	import { getAllContexts, onMount } from 'svelte';
	onMount(() => {
		console.log('run 0.0.0.0.1.2 0');
		return () => console.log('teardown 0.0.0.0.1.2 0 ' + (document.getElementById('m0.0.0.0.1.2') !== null));
	});
	console.log('keys 0.0.0.0.1.2 1 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m0.0.0.0.1.2"></i>
