<script>
	import { getAllContexts, onMount } from 'svelte';
	console.log('keys 0.0.1.0.0 0 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 0.0.1.0.0 1');
		return () => console.log('teardown 0.0.1.0.0 1 ' + (document.getElementById('m0.0.1.0.0') !== null));
	});
</script>

<i id="m0.0.1.0.0"></i>
