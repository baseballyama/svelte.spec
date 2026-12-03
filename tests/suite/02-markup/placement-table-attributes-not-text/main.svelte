<script>
	let value = $state(1);
</script>

<table title={value} style:color={value ? 'red' : 'blue'} class="not {value} text">
	<tbody></tbody>
</table>
