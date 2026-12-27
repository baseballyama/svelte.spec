<svelte:options runes />

<script>
	import One from './One.svelte';
	let props = $props();
</script>

<One {...props} />
