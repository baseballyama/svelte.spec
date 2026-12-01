<script>
	import Self from './main.svelte';
	let { depth = 0 } = $props();
</script>

<span>{depth}</span>
{#if depth < 2}<Self depth={depth + 1} />{/if}
