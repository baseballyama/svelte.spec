<script module>
	export { a };
</script>

<script>
	const x = 1;
</script>

{#snippet a()}{#if true}<p title={(() => x)()}>text</p>{/if}{/snippet}
