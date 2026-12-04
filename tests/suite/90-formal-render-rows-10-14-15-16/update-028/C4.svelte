<script>
	import { onDestroy, onMount } from 'svelte';
	onDestroy(() => console.log('teardown 0.0.1 0 ' + (document.getElementById('m0.0.1') !== null)));
	onMount(() => {
		console.log('run 0.0.1 1');
		return () => console.log('teardown 0.0.1 1 ' + (document.getElementById('m0.0.1') !== null));
	});
</script>

<i id="m0.0.1"></i>
