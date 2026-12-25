<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<h2 aria-hidden="true">x</h2>
<h2 aria-hidden="false">x</h2>
<h2 aria-hidden>x</h2>
<h2 aria-hidden="">x</h2>
<h2 aria-hidden={x}>x</h2>
<h2 aria-hidden="a{x}">x</h2>
<h2 ARIA-HIDDEN="true">x</h2>
