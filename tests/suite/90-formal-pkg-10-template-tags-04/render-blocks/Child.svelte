<script module>
	export { a };
</script>

{#snippet a(p)}{@const d = p * 2}{#if d > 2}<i>{d}</i>{:else}<b>{d}</b>{/if}{/snippet}
