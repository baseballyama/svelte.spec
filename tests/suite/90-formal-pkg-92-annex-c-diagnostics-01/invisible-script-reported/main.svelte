<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div><script aria-busy="true"></script></div>
<div><script ARIA-Busy="true" aria-atomic="false"></script></div>
<div><script aria-busy={x}></script></div>
<div><script aria-nope="a"></script></div>
<div><script role={x}></script></div>
<div><script ROLE="none"></script></div>
<div><script role></script></div>
