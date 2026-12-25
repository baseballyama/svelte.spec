<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div accesskey="k">x</div>
<div accesskey>x</div>
<div accesskey="">x</div>
<div accesskey={x}>x</div>
<div AccessKey="k">x</div>
<div accesskey="k" {...rest}>x</div>
