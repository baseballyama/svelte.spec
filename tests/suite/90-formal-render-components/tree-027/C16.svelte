<script>
	import { onDestroy, onMount } from 'svelte';
	onMount(() => {
		console.log('run 1.1.0.0.1 0');
	});
	onDestroy(() => console.log('teardown 1.1.0.0.1 1 ' + (document.getElementById('m1.1.0.0.1') !== null)));
</script>

<i id="m1.1.0.0.1"></i>
