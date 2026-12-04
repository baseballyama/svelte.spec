<script>
	import { getContext, onDestroy, onMount } from 'svelte';
	onDestroy(() => console.log('teardown 0.1.0.1.0 0 ' + (document.getElementById('m0.1.0.1.0') !== null)));
	onMount(() => {
		console.log('run 0.1.0.1.0 1');
	});
	console.log('init 0.1.0.1.0 2');
	$effect.pre(() => {
		console.log('init 0.1.0.1.0 3');
	});
	console.log('got 0.1.0.1.0 4 ' + String(getContext('c')));
</script>

<i id="m0.1.0.1.0"></i>
