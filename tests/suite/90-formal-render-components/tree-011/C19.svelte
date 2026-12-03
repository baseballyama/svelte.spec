<script>
	import { hasContext, onMount } from 'svelte';
	$effect(() => {
		console.log('run 1.1.1.0.1.0 0');
	});
	console.log('had 1.1.1.0.1.0 1 ' + hasContext('c'));
	onMount(() => {
		console.log('run 1.1.1.0.1.0 2');
		return () => console.log('teardown 1.1.1.0.1.0 2 ' + (document.getElementById('m1.1.1.0.1.0') !== null));
	});
</script>

<i id="m1.1.1.0.1.0"></i>
