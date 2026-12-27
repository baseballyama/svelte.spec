<svelte:options runes />

<script>
	import Waits from './Waits.svelte';
	let props = $props();
</script>

<Waits {...props} />
