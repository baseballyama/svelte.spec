<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div scope="row">x</div>
<div scope>x</div>
<div scope="">x</div>
<div scope={x}>x</div>
<div SCOPE="col">x</div>
<div scope="col" {...rest}>x</div>
