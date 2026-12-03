<script>
	import { hasContext, onMount } from 'svelte';
	$effect(() => {
		console.log('run 1.0.0.1.1.1 0');
		return () => console.log('teardown 1.0.0.1.1.1 0 ' + (document.getElementById('m1.0.0.1.1.1') !== null));
	});
	$effect(() => {
		console.log('run 1.0.0.1.1.1 1');
	});
	$effect(() => {
		console.log('run 1.0.0.1.1.1 2');
	});
	console.log('had 1.0.0.1.1.1 3 ' + hasContext('b'));
	console.log('had 1.0.0.1.1.1 4 ' + hasContext('b'));
	onMount(() => {
		console.log('run 1.0.0.1.1.1 5');
		return () => console.log('teardown 1.0.0.1.1.1 5 ' + (document.getElementById('m1.0.0.1.1.1') !== null));
	});
</script>

<i id="m1.0.0.1.1.1"></i>
