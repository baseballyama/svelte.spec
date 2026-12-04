<script>
	import { getContext, onDestroy, onMount } from 'svelte';
	$effect.pre(() => {
		console.log('init 0.1.0.2.0.0 0');
	});
	$effect.pre(() => {
		console.log('init 0.1.0.2.0.0 1');
	});
	console.log('got 0.1.0.2.0.0 2 ' + String(getContext('a')));
	onMount(() => {
		console.log('run 0.1.0.2.0.0 3');
	});
	console.log('got 0.1.0.2.0.0 4 ' + String(getContext('a')));
	onDestroy(() => console.log('teardown 0.1.0.2.0.0 5 ' + (document.getElementById('m0.1.0.2.0.0') !== null)));
</script>

<i id="m0.1.0.2.0.0"></i>
