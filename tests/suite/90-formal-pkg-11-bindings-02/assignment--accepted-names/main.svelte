<script>
	import Child from './Child.svelte';
	let { ...rest } = $props();
	let d = $derived(1);
</script>

{#snippet t()}{/snippet}
<Child bind:x={t} bind:rest bind:y={d} />
