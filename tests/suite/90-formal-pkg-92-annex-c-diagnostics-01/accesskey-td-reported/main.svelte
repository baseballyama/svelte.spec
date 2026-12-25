<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<td accesskey="k">x</td>
<td accesskey>x</td>
<td accesskey="">x</td>
<td accesskey={x}>x</td>
<td AccessKey="k">x</td>
<td accesskey="k" {...rest}>x</td>
