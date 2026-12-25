<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<h3 aria-hidden="true">x</h3>
<h3 aria-hidden="false">x</h3>
<h3 aria-hidden>x</h3>
<h3 aria-hidden="">x</h3>
<h3 aria-hidden={x}>x</h3>
<h3 aria-hidden="a{x}">x</h3>
<h3 ARIA-HIDDEN="true">x</h3>
