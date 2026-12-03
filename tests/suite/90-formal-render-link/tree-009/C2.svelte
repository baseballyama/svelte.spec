<script>
	import { onMount } from 'svelte';
	onMount(() => {
		console.log('run 0.0 0');
	});
	onMount(() => {
		console.log('run 0.0 1');
	});
	onMount(() => {
		console.log('run 0.0 2');
	});
	onMount(() => {
		console.log('run 0.0 3');
		return () => console.log('teardown 0.0 3 ' + (document.getElementById('m0.0') !== null));
	});
</script>

<i id="m0.0"></i>
