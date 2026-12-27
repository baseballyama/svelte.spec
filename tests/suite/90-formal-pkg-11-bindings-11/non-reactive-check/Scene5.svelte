<script>
	const o = { a: 'x', b: 'y' };
</script>

<!-- svelte-ignore binding_property_non_reactive -->
<input bind:value={o.a} />
