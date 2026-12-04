<script>
	import { onDestroy, onMount } from 'svelte';
	onDestroy(() => console.log('teardown 1.0.0.0 0 ' + (document.getElementById('m1.0.0.0') !== null)));
	onMount(() => {
		console.log('run 1.0.0.0 1');
	});
	onMount(() => {
		console.log('run 1.0.0.0 2');
	});
</script>

<i id="m1.0.0.0"></i>
