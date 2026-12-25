<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-rowcount="">x</div>
<div aria-rowcount=".5">x</div>
<div aria-rowcount="1.5">x</div>
<div aria-rowcount="1e-2">x</div>
<div aria-rowcount="1e400">x</div>
<div aria-rowcount="-Infinity">x</div>
<div aria-rowcount="Infinity">x</div>
<div aria-rowcount="infinity">x</div>
<div aria-rowcount="NaN">x</div>
<div aria-rowcount="-0x1">x</div>
<div aria-rowcount="1_000">x</div>
<div aria-rowcount="1n">x</div>
<div aria-rowcount="1,5">x</div>
<div aria-rowcount="1 2">x</div>
<div aria-rowcount="٧">x</div>
<div aria-rowcount="abc">x</div>
<div aria-rowcount="true">x</div>
<div aria-rowcount>x</div>
<div aria-rowcount=''>x</div>
<div aria-rowcount=true>x</div>
<div ARIA-ROWCOUNT="nope">x</div>
