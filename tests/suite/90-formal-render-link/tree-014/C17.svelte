<script>
	import { hasContext, onMount } from 'svelte';
	$effect(() => {
		console.log('run 2.0.0.1 0');
		return () => console.log('teardown 2.0.0.1 0 ' + (document.getElementById('m2.0.0.1') !== null));
	});
	console.log('had 2.0.0.1 1 ' + hasContext('a'));
	onMount(() => {
		console.log('run 2.0.0.1 2');
	});
</script>

<i id="m2.0.0.1"></i>
