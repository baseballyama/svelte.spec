<script>
	import { onMount } from 'svelte';
	onMount(() => {
		console.log('run 0.0.1.1.0.0 0');
	});
	$effect(() => {
		console.log('run 0.0.1.1.0.0 1');
	});
</script>

<i id="m0.0.1.1.0.0"></i>
