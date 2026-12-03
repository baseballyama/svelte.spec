<script>
	import { getContext, onDestroy, onMount } from 'svelte';
	onMount(() => {
		console.log('run 0.0 0');
	});
	$effect(() => {
		console.log('run 0.0 1');
	});
	$effect.pre(() => {
		console.log('init 0.0 2');
	});
	console.log('got 0.0 3 ' + String(getContext('b')));
	onDestroy(() => console.log('teardown 0.0 4 ' + (document.getElementById('m0.0') !== null)));
</script>

<i id="m0.0"></i>
