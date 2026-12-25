<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<th accesskey="k">x</th>
<th accesskey>x</th>
<th accesskey="">x</th>
<th accesskey={x}>x</th>
<th AccessKey="k">x</th>
<th accesskey="k" {...rest}>x</th>
