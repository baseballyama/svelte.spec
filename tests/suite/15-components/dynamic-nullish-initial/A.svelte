<script>
	import { onMount } from 'svelte';
	let { label = '' } = $props();
	onMount(() => {
		console.log('mount A');
		return () => console.log('destroy A');
	});
</script>

<p>A{label}</p>
