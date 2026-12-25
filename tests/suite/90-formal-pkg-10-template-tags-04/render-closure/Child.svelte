<script module>
	const n = 'module';
	export { a };
</script>

{#snippet a(p)}<i>{n}{p}{@render b()}</i>{/snippet}
{#snippet b()}<b>exporter</b>{/snippet}
