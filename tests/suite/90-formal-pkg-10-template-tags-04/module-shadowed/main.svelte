<script module>
	const b = 'module';
	const inner = typeof b;
	export const read = () => [inner, typeof b].join();
</script>

<script>
	const x = 1;
</script>

{#snippet b()}{x}{/snippet}
<i>{read()}</i>{@render b()}
