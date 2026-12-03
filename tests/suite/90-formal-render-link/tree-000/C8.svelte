<script>
	import { getContext, hasContext, onMount } from 'svelte';
	$effect(() => {
		console.log('run 0.0.0.1 0');
	});
	console.log('got 0.0.0.1 1 ' + String(getContext('c')));
	console.log('had 0.0.0.1 2 ' + hasContext('c'));
	$effect(() => {
		console.log('run 0.0.0.1 3');
		return () => console.log('teardown 0.0.0.1 3 ' + (document.getElementById('m0.0.0.1') !== null));
	});
	onMount(() => {
		console.log('run 0.0.0.1 4');
		return () => console.log('teardown 0.0.0.1 4 ' + (document.getElementById('m0.0.0.1') !== null));
	});
</script>

<i id="m0.0.0.1"></i>
