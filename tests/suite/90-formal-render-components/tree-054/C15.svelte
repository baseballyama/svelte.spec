<script>
	import { getContext, onMount } from 'svelte';
	console.log('got 1.0.0 0 ' + String(getContext('c')));
	$effect(() => {
		console.log('run 1.0.0 1');
		return () => console.log('teardown 1.0.0 1 ' + (document.getElementById('m1.0.0') !== null));
	});
	onMount(() => {
		console.log('run 1.0.0 2');
	});
	console.log('got 1.0.0 3 ' + String(getContext('c')));
</script>

<i id="m1.0.0"></i>
