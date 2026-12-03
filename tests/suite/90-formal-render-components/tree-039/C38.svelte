<script>
	import { getAllContexts, onMount } from 'svelte';
	onMount(() => {
		console.log('run 2.1.0.1.0 0');
	});
	$effect.pre(() => {
		console.log('init 2.1.0.1.0 1');
	});
	console.log('keys 2.1.0.1.0 2 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 2.1.0.1.0 3');
		return () => console.log('teardown 2.1.0.1.0 3 ' + (document.getElementById('m2.1.0.1.0') !== null));
	});
</script>

<i id="m2.1.0.1.0"></i>
