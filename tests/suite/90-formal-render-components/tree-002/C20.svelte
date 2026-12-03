<script>
	import { onMount } from 'svelte';
	onMount(() => {
		console.log('run 1.1.0.0 0');
	});
	$effect.pre(() => {
		console.log('init 1.1.0.0 1');
	});
</script>

<i id="m1.1.0.0"></i>
