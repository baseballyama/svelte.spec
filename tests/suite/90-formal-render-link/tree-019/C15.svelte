<script>
	import { getAllContexts, onMount } from 'svelte';
	console.log('keys 1.2.0.1.0.0 0 ' + [...getAllContexts().keys()].join(','));
	console.log('init 1.2.0.1.0.0 1');
	onMount(() => {
		console.log('run 1.2.0.1.0.0 2');
		return () => console.log('teardown 1.2.0.1.0.0 2 ' + (document.getElementById('m1.2.0.1.0.0') !== null));
	});
	onMount(() => {
		console.log('run 1.2.0.1.0.0 3');
	});
</script>

<i id="m1.2.0.1.0.0"></i>
