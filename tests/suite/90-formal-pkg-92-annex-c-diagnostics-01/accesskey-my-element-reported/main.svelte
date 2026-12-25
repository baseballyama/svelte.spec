<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<my-element accesskey="k">x</my-element>
<my-element accesskey>x</my-element>
<my-element accesskey="">x</my-element>
<my-element accesskey={x}>x</my-element>
<my-element AccessKey="k">x</my-element>
<my-element accesskey="k" {...rest}>x</my-element>
