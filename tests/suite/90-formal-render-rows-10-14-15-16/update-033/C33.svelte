<script>
	import { getContext, onDestroy, onMount } from 'svelte';
	onMount(() => {
		console.log('run 0.2.1.2.0.0 0');
		return () => console.log('teardown 0.2.1.2.0.0 0 ' + (document.getElementById('m0.2.1.2.0.0') !== null));
	});
	console.log('got 0.2.1.2.0.0 1 ' + String(getContext('a')));
	onMount(() => {
		console.log('run 0.2.1.2.0.0 2');
	});
	onMount(() => {
		console.log('run 0.2.1.2.0.0 3');
		return () => console.log('teardown 0.2.1.2.0.0 3 ' + (document.getElementById('m0.2.1.2.0.0') !== null));
	});
	onDestroy(() => console.log('teardown 0.2.1.2.0.0 4 ' + (document.getElementById('m0.2.1.2.0.0') !== null)));
</script>

<i id="m0.2.1.2.0.0"></i>
