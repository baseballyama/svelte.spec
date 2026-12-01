<script>
	const v = await Promise.resolve('<tr><td>y</td></tr>');
</script>

<table>{@html v}</table>
