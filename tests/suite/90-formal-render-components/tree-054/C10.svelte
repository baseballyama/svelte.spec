<script>
	import { getContext, onMount } from 'svelte';
	$effect(() => {
		console.log('run 0.0.2.0.0 0');
		return () => console.log('teardown 0.0.2.0.0 0 ' + (document.getElementById('m0.0.2.0.0') !== null));
	});
	onMount(() => {
		console.log('run 0.0.2.0.0 1');
	});
	console.log('got 0.0.2.0.0 2 ' + String(getContext('b')));
	onMount(() => {
		console.log('run 0.0.2.0.0 3');
		return () => console.log('teardown 0.0.2.0.0 3 ' + (document.getElementById('m0.0.2.0.0') !== null));
	});
	$effect(() => {
		console.log('run 0.0.2.0.0 4');
		return () => console.log('teardown 0.0.2.0.0 4 ' + (document.getElementById('m0.0.2.0.0') !== null));
	});
</script>

<i id="m0.0.2.0.0"></i>
