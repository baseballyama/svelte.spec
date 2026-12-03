<script>
	import { onDestroy, onMount } from 'svelte';
	onMount(() => {
		console.log('run 0.1.0.1.0 0');
		return () => console.log('teardown 0.1.0.1.0 0 ' + (document.getElementById('m0.1.0.1.0') !== null));
	});
	onDestroy(() => console.log('teardown 0.1.0.1.0 1 ' + (document.getElementById('m0.1.0.1.0') !== null)));
	onMount(() => {
		console.log('run 0.1.0.1.0 2');
	});
	onMount(() => {
		console.log('run 0.1.0.1.0 3');
		return () => console.log('teardown 0.1.0.1.0 3 ' + (document.getElementById('m0.1.0.1.0') !== null));
	});
	onMount(() => {
		console.log('run 0.1.0.1.0 4');
		return () => console.log('teardown 0.1.0.1.0 4 ' + (document.getElementById('m0.1.0.1.0') !== null));
	});
</script>

<i id="m0.1.0.1.0"></i>
