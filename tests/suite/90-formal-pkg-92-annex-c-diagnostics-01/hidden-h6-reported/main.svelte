<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<h6 aria-hidden="true">x</h6>
<h6 aria-hidden="false">x</h6>
<h6 aria-hidden>x</h6>
<h6 aria-hidden="">x</h6>
<h6 aria-hidden={x}>x</h6>
<h6 aria-hidden="a{x}">x</h6>
<h6 ARIA-HIDDEN="true">x</h6>
