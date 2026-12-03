<script>
	import { getAllContexts, hasContext, onMount } from 'svelte';
	console.log('keys 1.0.0.0 0 ' + [...getAllContexts().keys()].join(','));
	console.log('had 1.0.0.0 1 ' + hasContext('b'));
	onMount(() => {
		console.log('run 1.0.0.0 2');
		return () => console.log('teardown 1.0.0.0 2 ' + (document.getElementById('m1.0.0.0') !== null));
	});
</script>

<i id="m1.0.0.0"></i>
