<script module>
	export { a };
</script>

{#snippet a()}{#snippet b()}b{/snippet}{const c = 1}{@render b()}{c}{/snippet}
