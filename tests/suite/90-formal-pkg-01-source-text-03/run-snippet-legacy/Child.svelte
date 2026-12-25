<script module>
	export { a };
</script>

<script>
	export let x = 'x';
</script>

{#snippet a(p)}<i>{p}</i>{/snippet}
<p>{x}</p>
