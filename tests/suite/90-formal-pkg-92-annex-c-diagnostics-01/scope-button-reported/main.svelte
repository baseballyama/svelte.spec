<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<button title="t" scope="row">x</button>
<button title="t" scope>x</button>
<button title="t" scope="">x</button>
<button title="t" scope={x}>x</button>
<button title="t" SCOPE="col">x</button>
<button title="t" scope="col" {...rest}>x</button>
