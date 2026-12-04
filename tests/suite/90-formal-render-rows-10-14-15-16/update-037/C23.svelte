<script>
	import { getContext, onDestroy, onMount } from 'svelte';
	onMount(() => {
		console.log('run 1.2.0.0 0');
	});
	onMount(() => {
		console.log('run 1.2.0.0 1');
	});
	onDestroy(() => console.log('teardown 1.2.0.0 2 ' + (document.getElementById('m1.2.0.0') !== null)));
	console.log('got 1.2.0.0 3 ' + String(getContext('c')));
	$effect(() => {
		console.log('run 1.2.0.0 4');
	});
	onDestroy(() => console.log('teardown 1.2.0.0 5 ' + (document.getElementById('m1.2.0.0') !== null)));
</script>

<i id="m1.2.0.0"></i>
