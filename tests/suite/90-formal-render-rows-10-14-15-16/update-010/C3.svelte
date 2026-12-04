<script>
	import { getContext, onDestroy, onMount } from 'svelte';
	$effect.pre(() => {
		console.log('init 0.0.0.0.0 0');
	});
	onDestroy(() => console.log('teardown 0.0.0.0.0 1 ' + (document.getElementById('m0.0.0.0.0') !== null)));
	console.log('got 0.0.0.0.0 2 ' + String(getContext('a')));
	onMount(() => {
		console.log('run 0.0.0.0.0 3');
		return () => console.log('teardown 0.0.0.0.0 3 ' + (document.getElementById('m0.0.0.0.0') !== null));
	});
</script>

<i id="m0.0.0.0.0"></i>
