<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div><style aria-busy="true"></style></div>
<div><style ARIA-Busy="true" aria-atomic="false"></style></div>
<div><style aria-busy={x}></style></div>
<div><style aria-nope="a"></style></div>
<div><style role={x}></style></div>
<div><style ROLE="none"></style></div>
<div><style role></style></div>
