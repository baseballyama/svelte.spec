<script>
	let raw = $state('<tr><td>1</td><td>2</td></tr>');
</script>

<button onclick={() => (raw = '<tr><td>3</td></tr><tr><td>4</td></tr>')}>change</button>
<table>
	<tbody>
		<tr><td>5</td><td>7</td></tr>
		{@html raw}
	</tbody>
</table>
