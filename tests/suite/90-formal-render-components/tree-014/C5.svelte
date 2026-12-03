<script>
	import { getContext, onDestroy, onMount } from 'svelte';
	onMount(() => {
		console.log('run 0.0.0.0.0.2 0');
	});
	$effect.pre(() => {
		console.log('init 0.0.0.0.0.2 1');
	});
	console.log('got 0.0.0.0.0.2 2 ' + String(getContext('b')));
	onMount(() => {
		console.log('run 0.0.0.0.0.2 3');
	});
	console.log('init 0.0.0.0.0.2 4');
	onDestroy(() => console.log('teardown 0.0.0.0.0.2 5 ' + (document.getElementById('m0.0.0.0.0.2') !== null)));
</script>

<i id="m0.0.0.0.0.2"></i>
