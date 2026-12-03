<script>
	let { x } = $props();
	const a = { b() {} };
	const v = 1;
</script>

{#snippet s()}x{/snippet}
{@render s.apply(null, [])}
