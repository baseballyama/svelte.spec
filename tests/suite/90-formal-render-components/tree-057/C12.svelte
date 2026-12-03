<script>
	import { getContext, onDestroy, onMount } from 'svelte';
	onMount(() => {
		console.log('run 0.1.1.1.1.1 0');
		return () => console.log('teardown 0.1.1.1.1.1 0 ' + (document.getElementById('m0.1.1.1.1.1') !== null));
	});
	console.log('got 0.1.1.1.1.1 1 ' + String(getContext('a')));
	onMount(() => {
		console.log('run 0.1.1.1.1.1 2');
	});
	$effect(() => {
		console.log('run 0.1.1.1.1.1 3');
	});
	onDestroy(() => console.log('teardown 0.1.1.1.1.1 4 ' + (document.getElementById('m0.1.1.1.1.1') !== null)));
</script>

<i id="m0.1.1.1.1.1"></i>
