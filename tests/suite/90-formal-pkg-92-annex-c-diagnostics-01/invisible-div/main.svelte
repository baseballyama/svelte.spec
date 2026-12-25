<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-busy="true">x</div>
<div ARIA-Busy="true" aria-atomic="false">x</div>
<div aria-busy={x}>x</div>
<div aria-nope="a">x</div>
<div aria="a" ariabusy="b">x</div>
<div role={x}>x</div>
<div ROLE="none">x</div>
<div role>x</div>
