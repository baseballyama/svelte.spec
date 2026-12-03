<script>
	import { onMount } from 'svelte';
	onMount(() => {
		console.log('run 2.1.2 0');
	});
	$effect.pre(() => {
		console.log('init 2.1.2 1');
	});
</script>

<i id="m2.1.2"></i>
