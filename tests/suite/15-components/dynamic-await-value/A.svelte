<script>
	import { onMount } from 'svelte';
	onMount(() => {
		console.log('A mount');
		return () => console.log('A destroy');
	});
</script>

<p>A</p>
