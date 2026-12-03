<script>
	import { getContext, onMount } from 'svelte';
	onMount(() => {
		console.log('run 2.0.1.1.0 0');
		return () => console.log('teardown 2.0.1.1.0 0 ' + (document.getElementById('m2.0.1.1.0') !== null));
	});
	onMount(() => {
		console.log('run 2.0.1.1.0 1');
	});
	console.log('got 2.0.1.1.0 2 ' + String(getContext('c')));
	onMount(() => {
		console.log('run 2.0.1.1.0 3');
	});
	$effect(() => {
		console.log('run 2.0.1.1.0 4');
		return () => console.log('teardown 2.0.1.1.0 4 ' + (document.getElementById('m2.0.1.1.0') !== null));
	});
</script>

<i id="m2.0.1.1.0"></i>
