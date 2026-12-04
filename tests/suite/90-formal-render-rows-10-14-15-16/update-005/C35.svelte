<script>
	import { getAllContexts, hasContext, onMount } from 'svelte';
	$effect.pre(() => {
		console.log('init 2.2.1.0 0');
	});
	console.log('keys 2.2.1.0 1 ' + [...getAllContexts().keys()].join(','));
	console.log('had 2.2.1.0 2 ' + hasContext('a'));
	onMount(() => {
		console.log('run 2.2.1.0 3');
		return () => console.log('teardown 2.2.1.0 3 ' + (document.getElementById('m2.2.1.0') !== null));
	});
	onMount(() => {
		console.log('run 2.2.1.0 4');
		return () => console.log('teardown 2.2.1.0 4 ' + (document.getElementById('m2.2.1.0') !== null));
	});
</script>

<i id="m2.2.1.0"></i>
