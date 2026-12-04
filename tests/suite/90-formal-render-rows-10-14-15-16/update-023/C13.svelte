<script>
	import { onDestroy, onMount } from 'svelte';
	onMount(() => {
		console.log('run 2.0.0.0.1.1 0');
	});
	onDestroy(() => console.log('teardown 2.0.0.0.1.1 1 ' + (document.getElementById('m2.0.0.0.1.1') !== null)));
</script>

<i id="m2.0.0.0.1.1"></i>
