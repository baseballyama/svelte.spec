<script>
	import { onMount } from 'svelte';
	$effect.pre(() => {
		console.log('init 1 0');
	});
	onMount(() => {
		console.log('run 1 1');
	});
</script>

<i id="m1"></i>
