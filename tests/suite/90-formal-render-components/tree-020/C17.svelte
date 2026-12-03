<script>
	import { getAllContexts, onMount } from 'svelte';
	console.log('keys 0.2.0.0.1.0 0 ' + [...getAllContexts().keys()].join(','));
	$effect.pre(() => {
		console.log('init 0.2.0.0.1.0 1');
	});
	console.log('init 0.2.0.0.1.0 2');
	onMount(() => {
		console.log('run 0.2.0.0.1.0 3');
	});
	onMount(() => {
		console.log('run 0.2.0.0.1.0 4');
	});
	onMount(() => {
		console.log('run 0.2.0.0.1.0 5');
		return () => console.log('teardown 0.2.0.0.1.0 5 ' + (document.getElementById('m0.2.0.0.1.0') !== null));
	});
</script>

<i id="m0.2.0.0.1.0"></i>
