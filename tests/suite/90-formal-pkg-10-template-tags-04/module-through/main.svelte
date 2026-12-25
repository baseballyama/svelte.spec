<script module>
	const inner = typeof b;
	export const read = () => [inner, typeof b].join();
</script>

<script>
	const x = 1;
</script>

{#snippet b()}{@render c()}{/snippet}
{#snippet c()}{x}{/snippet}
<i>{read()}</i>
