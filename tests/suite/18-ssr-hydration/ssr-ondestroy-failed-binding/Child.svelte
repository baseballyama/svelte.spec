<script>
	import { onDestroy } from 'svelte';
	let { value = $bindable() } = $props();
	onDestroy(() => console.log('destroy child'));
</script>

{value}
