<script module>
	export { a };
</script>

<script>
	export let y = 'y';
</script>

<p>{y}</p>

{#snippet a(p)}<i>{p}</i>{/snippet}
