<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<h5 aria-hidden="true">x</h5>
<h5 aria-hidden="false">x</h5>
<h5 aria-hidden>x</h5>
<h5 aria-hidden="">x</h5>
<h5 aria-hidden={x}>x</h5>
<h5 aria-hidden="a{x}">x</h5>
<h5 ARIA-HIDDEN="true">x</h5>
