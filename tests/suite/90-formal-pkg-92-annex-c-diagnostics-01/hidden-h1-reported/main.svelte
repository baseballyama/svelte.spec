<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<h1 aria-hidden="true">x</h1>
<h1 aria-hidden="false">x</h1>
<h1 aria-hidden>x</h1>
<h1 aria-hidden="">x</h1>
<h1 aria-hidden={x}>x</h1>
<h1 aria-hidden="a{x}">x</h1>
<h1 ARIA-HIDDEN="true">x</h1>
