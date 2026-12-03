<script>
	let { x } = $props();
	const a = { b() {} };
	const v = 1;
</script>

{#snippet s()}x{/snippet}
{#if true}{@const { a, b } = x}{a}{b}{/if}
