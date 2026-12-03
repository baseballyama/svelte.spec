<script>
	import { onDestroy, onMount } from 'svelte';
	onMount(() => {
		console.log('run 0.0.0.0.2 0');
	});
	onDestroy(() => console.log('teardown 0.0.0.0.2 1 ' + (document.getElementById('m0.0.0.0.2') !== null)));
</script>

<i id="m0.0.0.0.2"></i>
