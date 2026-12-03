<script>
	import { getContext, onDestroy, onMount } from 'svelte';
	$effect.pre(() => {
		console.log('init 0.1 0');
	});
	onMount(() => {
		console.log('run 0.1 1');
		return () => console.log('teardown 0.1 1 ' + (document.getElementById('m0.1') !== null));
	});
	onMount(() => {
		console.log('run 0.1 2');
	});
	console.log('got 0.1 3 ' + String(getContext('b')));
	onDestroy(() => console.log('teardown 0.1 4 ' + (document.getElementById('m0.1') !== null)));
</script>

<i id="m0.1"></i>
