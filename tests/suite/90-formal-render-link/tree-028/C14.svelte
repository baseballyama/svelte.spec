<script>
	import { hasContext, onMount } from 'svelte';
	onMount(() => {
		console.log('run 1.1.1.0.0.1 0');
	});
	console.log('had 1.1.1.0.0.1 1 ' + hasContext('b'));
	console.log('had 1.1.1.0.0.1 2 ' + hasContext('a'));
	$effect(() => {
		console.log('run 1.1.1.0.0.1 3');
		return () => console.log('teardown 1.1.1.0.0.1 3 ' + (document.getElementById('m1.1.1.0.0.1') !== null));
	});
</script>

<i id="m1.1.1.0.0.1"></i>
