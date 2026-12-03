<script>
	let { x } = $props();
	const a = { b() {} };
	const v = 1;
</script>

{#snippet s()}x{/snippet}
{#snippet t(a = 1)}{a}{/snippet}{@render t()}
