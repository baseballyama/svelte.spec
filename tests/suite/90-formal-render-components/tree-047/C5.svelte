<script>
	import { getAllContexts, onMount } from 'svelte';
	onMount(() => {
		console.log('run 0.1.0.0 0');
	});
	onMount(() => {
		console.log('run 0.1.0.0 1');
		return () => console.log('teardown 0.1.0.0 1 ' + (document.getElementById('m0.1.0.0') !== null));
	});
	console.log('keys 0.1.0.0 2 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 0.1.0.0 3');
		return () => console.log('teardown 0.1.0.0 3 ' + (document.getElementById('m0.1.0.0') !== null));
	});
	onMount(() => {
		console.log('run 0.1.0.0 4');
	});
	onMount(() => {
		console.log('run 0.1.0.0 5');
		return () => console.log('teardown 0.1.0.0 5 ' + (document.getElementById('m0.1.0.0') !== null));
	});
</script>

<i id="m0.1.0.0"></i>
