<script module>
	const inner = typeof b;
	export const read = () => [inner, typeof b].join();
</script>

{#snippet b(p)}{read}{p}{@render c()}{/snippet}
{#snippet c()}c{/snippet}
<i>{read()}</i>
