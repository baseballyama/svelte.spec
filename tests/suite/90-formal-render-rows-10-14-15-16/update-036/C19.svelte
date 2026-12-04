<script>
	import { onDestroy, onMount } from 'svelte';
	onMount(() => {
		console.log('run 1.0.0.1.0.2 0');
	});
	onMount(() => {
		console.log('run 1.0.0.1.0.2 1');
		return () => console.log('teardown 1.0.0.1.0.2 1 ' + (document.getElementById('m1.0.0.1.0.2') !== null));
	});
	onDestroy(() => console.log('teardown 1.0.0.1.0.2 2 ' + (document.getElementById('m1.0.0.1.0.2') !== null)));
</script>

<i id="m1.0.0.1.0.2"></i>
