<script>
	import { hasContext, onMount } from 'svelte';
	$effect.pre(() => {
		console.log('init 0.0.1.0.0 0');
	});
	console.log('had 0.0.1.0.0 1 ' + hasContext('c'));
	$effect(() => {
		console.log('run 0.0.1.0.0 2');
		return () => console.log('teardown 0.0.1.0.0 2 ' + (document.getElementById('m0.0.1.0.0') !== null));
	});
	onMount(() => {
		console.log('run 0.0.1.0.0 3');
		return () => console.log('teardown 0.0.1.0.0 3 ' + (document.getElementById('m0.0.1.0.0') !== null));
	});
</script>

<i id="m0.0.1.0.0"></i>
