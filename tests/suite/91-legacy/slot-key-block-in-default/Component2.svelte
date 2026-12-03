<script>
	import { onMount } from 'svelte';
	onMount(() => {
		console.log('mount');
		return () => console.log('unmount');
	});
</script>
