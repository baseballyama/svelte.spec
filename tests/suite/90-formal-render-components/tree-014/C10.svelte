<script>
	import { getContext, onDestroy, onMount } from 'svelte';
	$effect.pre(() => {
		console.log('init 0.0.0.2.0.1 0');
	});
	console.log('got 0.0.0.2.0.1 1 ' + String(getContext('c')));
	onDestroy(() => console.log('teardown 0.0.0.2.0.1 2 ' + (document.getElementById('m0.0.0.2.0.1') !== null)));
	onDestroy(() => console.log('teardown 0.0.0.2.0.1 3 ' + (document.getElementById('m0.0.0.2.0.1') !== null)));
	onMount(() => {
		console.log('run 0.0.0.2.0.1 4');
		return () => console.log('teardown 0.0.0.2.0.1 4 ' + (document.getElementById('m0.0.0.2.0.1') !== null));
	});
</script>

<i id="m0.0.0.2.0.1"></i>
