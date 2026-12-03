<script>
	let { x } = $props();
	const a = { b() {} };
	const v = 1;
</script>

{#snippet s()}x{/snippet}
{#if true}{@const a = (1, 2)}{a}{/if}
