<script>
	import { onDestroy, onMount } from 'svelte';
	onMount(() => {
		console.log('run 0.1.1.0.0 0');
	});
	onDestroy(() => console.log('teardown 0.1.1.0.0 1 ' + (document.getElementById('m0.1.1.0.0') !== null)));
</script>

<i id="m0.1.1.0.0"></i>
