<script>
	import { getContext, onMount } from 'svelte';
	console.log('got 0.0.0.0.0 0 ' + String(getContext('c')));
	onMount(() => {
		console.log('run 0.0.0.0.0 1');
		return () => console.log('teardown 0.0.0.0.0 1 ' + (document.getElementById('m0.0.0.0.0') !== null));
	});
	console.log('got 0.0.0.0.0 2 ' + String(getContext('a')));
	$effect(() => {
		console.log('run 0.0.0.0.0 3');
		return () => console.log('teardown 0.0.0.0.0 3 ' + (document.getElementById('m0.0.0.0.0') !== null));
	});
</script>

<i id="m0.0.0.0.0"></i>
