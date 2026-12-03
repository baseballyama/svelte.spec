<script>
	import { onMount } from 'svelte';
	onMount(() => {
		console.log('Sibling mount');
		return () => console.log('Sibling destroy');
	});
</script>

<p>s</p>
