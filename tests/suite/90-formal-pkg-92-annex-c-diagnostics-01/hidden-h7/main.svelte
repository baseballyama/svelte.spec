<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<h7 aria-hidden="true">x</h7>
<h7 aria-hidden="false">x</h7>
<h7 aria-hidden>x</h7>
<h7 aria-hidden="">x</h7>
<h7 aria-hidden={x}>x</h7>
<h7 aria-hidden="a{x}">x</h7>
<h7 ARIA-HIDDEN="true">x</h7>
<h7 aria-hide={x}>x</h7>
<h7 hidden>x</h7>
