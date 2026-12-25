<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<h4 aria-hidden="true">x</h4>
<h4 aria-hidden="false">x</h4>
<h4 aria-hidden>x</h4>
<h4 aria-hidden="">x</h4>
<h4 aria-hidden={x}>x</h4>
<h4 aria-hidden="a{x}">x</h4>
<h4 ARIA-HIDDEN="true">x</h4>
