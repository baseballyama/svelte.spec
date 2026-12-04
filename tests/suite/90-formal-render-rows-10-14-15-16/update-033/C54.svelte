<script>
	import { getAllContexts, onMount } from 'svelte';
	$effect.pre(() => {
		console.log('init 2.0.1 0');
	});
	$effect.pre(() => {
		console.log('init 2.0.1 1');
	});
	onMount(() => {
		console.log('run 2.0.1 2');
	});
	console.log('keys 2.0.1 3 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 2.0.1 4');
		return () => console.log('teardown 2.0.1 4 ' + (document.getElementById('m2.0.1') !== null));
	});
</script>

<i id="m2.0.1"></i>
