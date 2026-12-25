<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<button title="t" accesskey="k">x</button>
<button title="t" accesskey>x</button>
<button title="t" accesskey="">x</button>
<button title="t" accesskey={x}>x</button>
<button title="t" AccessKey="k">x</button>
<button title="t" accesskey="k" {...rest}>x</button>
