<script>
	import { onDestroy, onMount } from 'svelte';
	onDestroy(() => console.log('teardown 0.0.1.0.0.0 0 ' + (document.getElementById('m0.0.1.0.0.0') !== null)));
	onMount(() => {
		console.log('run 0.0.1.0.0.0 1');
	});
</script>

<i id="m0.0.1.0.0.0"></i>
