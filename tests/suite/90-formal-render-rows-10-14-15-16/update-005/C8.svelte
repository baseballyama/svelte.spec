<script>
	import { getAllContexts, hasContext, onMount } from 'svelte';
	console.log('had 0.1.0.0.0.0 0 ' + hasContext('b'));
	console.log('keys 0.1.0.0.0.0 1 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 0.1.0.0.0.0 2');
	});
	$effect.pre(() => {
		console.log('init 0.1.0.0.0.0 3');
	});
	onMount(() => {
		console.log('run 0.1.0.0.0.0 4');
		return () => console.log('teardown 0.1.0.0.0.0 4 ' + (document.getElementById('m0.1.0.0.0.0') !== null));
	});
</script>

<i id="m0.1.0.0.0.0"></i>
