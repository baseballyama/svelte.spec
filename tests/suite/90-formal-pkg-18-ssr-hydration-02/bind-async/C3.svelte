<svelte:options runes />

<script>
	import C4 from './C4.svelte';

	let { value: v0 = $bindable() } = $props();
</script>

{v0}<C4 bind:value={v0} />
