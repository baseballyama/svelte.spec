<script>
	import { onMount } from 'svelte';
	$effect.pre(() => {
		console.log('init 0 0');
	});
	onMount(() => {
		console.log('run 0 1');
	});
	onMount(() => {
		console.log('run 0 2');
	});
</script>

<i id="m0"></i>
