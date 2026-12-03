<script>
	import { getContext, onDestroy, onMount } from 'svelte';
	onDestroy(() => console.log('teardown 0.0.1.0.1 0 ' + (document.getElementById('m0.0.1.0.1') !== null)));
	console.log('got 0.0.1.0.1 1 ' + String(getContext('b')));
	onMount(() => {
		console.log('run 0.0.1.0.1 2');
	});
	onMount(() => {
		console.log('run 0.0.1.0.1 3');
		return () => console.log('teardown 0.0.1.0.1 3 ' + (document.getElementById('m0.0.1.0.1') !== null));
	});
	onDestroy(() => console.log('teardown 0.0.1.0.1 4 ' + (document.getElementById('m0.0.1.0.1') !== null)));
	onDestroy(() => console.log('teardown 0.0.1.0.1 5 ' + (document.getElementById('m0.0.1.0.1') !== null)));
</script>

<i id="m0.0.1.0.1"></i>
