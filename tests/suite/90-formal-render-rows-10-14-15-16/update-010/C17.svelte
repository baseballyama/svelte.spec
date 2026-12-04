<script>
	import { getAllContexts, onMount } from 'svelte';
	onMount(() => {
		console.log('run 2.0 0');
	});
	console.log('keys 2.0 1 ' + [...getAllContexts().keys()].join(','));
	$effect.pre(() => {
		console.log('init 2.0 2');
	});
	$effect(() => {
		console.log('run 2.0 3');
		return () => console.log('teardown 2.0 3 ' + (document.getElementById('m2.0') !== null));
	});
</script>

<i id="m2.0"></i>
