<script>
	import { onMount } from 'svelte';
	$effect(() => {
		console.log('run 0.0.0.0.0 0');
	});
	onMount(() => {
		console.log('run 0.0.0.0.0 1');
		return () => console.log('teardown 0.0.0.0.0 1 ' + (document.getElementById('m0.0.0.0.0') !== null));
	});
</script>

<i id="m0.0.0.0.0"></i>
