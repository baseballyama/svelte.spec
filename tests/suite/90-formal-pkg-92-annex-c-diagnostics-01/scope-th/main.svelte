<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<th scope="row">x</th>
<th scope>x</th>
<th scope="">x</th>
<th scope={x}>x</th>
<th SCOPE="col">x</th>
<th scoped>x</th>
<th scope="col" {...rest}>x</th>
