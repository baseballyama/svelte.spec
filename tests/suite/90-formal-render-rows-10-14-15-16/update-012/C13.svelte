<script>
	import { hasContext, onMount } from 'svelte';
	console.log('had 0.0.0.2.1.0 0 ' + hasContext('c'));
	onMount(() => {
		console.log('run 0.0.0.2.1.0 1');
		return () => console.log('teardown 0.0.0.2.1.0 1 ' + (document.getElementById('m0.0.0.2.1.0') !== null));
	});
	onMount(() => {
		console.log('run 0.0.0.2.1.0 2');
	});
	$effect(() => {
		console.log('run 0.0.0.2.1.0 3');
		return () => console.log('teardown 0.0.0.2.1.0 3 ' + (document.getElementById('m0.0.0.2.1.0') !== null));
	});
</script>

<i id="m0.0.0.2.1.0"></i>
