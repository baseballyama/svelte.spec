<script>
	import { onDestroy, onMount } from 'svelte';
	onMount(() => {
		console.log('run 2.2.0.0 0');
		return () => console.log('teardown 2.2.0.0 0 ' + (document.getElementById('m2.2.0.0') !== null));
	});
	onMount(() => {
		console.log('run 2.2.0.0 1');
	});
	onDestroy(() => console.log('teardown 2.2.0.0 2 ' + (document.getElementById('m2.2.0.0') !== null)));
</script>

<i id="m2.2.0.0"></i>
