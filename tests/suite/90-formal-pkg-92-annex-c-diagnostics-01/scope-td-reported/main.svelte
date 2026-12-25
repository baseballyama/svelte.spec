<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<td scope="row">x</td>
<td scope>x</td>
<td scope="">x</td>
<td scope={x}>x</td>
<td SCOPE="col">x</td>
<td scope="col" {...rest}>x</td>
