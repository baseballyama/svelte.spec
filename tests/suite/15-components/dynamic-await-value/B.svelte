<script>
	import { onMount } from 'svelte';
	onMount(() => {
		console.log('B mount');
		return () => console.log('B destroy');
	});
</script>

<p>B</p>
