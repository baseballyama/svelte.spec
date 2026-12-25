<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<my-element scope="row">x</my-element>
<my-element scope>x</my-element>
<my-element scope="">x</my-element>
<my-element scope={x}>x</my-element>
<my-element SCOPE="col">x</my-element>
<my-element scope="col" {...rest}>x</my-element>
