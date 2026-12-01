<script>
	import { onMount } from 'svelte';
	let { label = '' } = $props();
	onMount(() => {
		console.log('mount B');
		return () => console.log('destroy B');
	});
</script>

<p>B{label}</p>
