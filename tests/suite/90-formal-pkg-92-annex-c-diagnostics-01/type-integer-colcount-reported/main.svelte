<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-colcount="">x</div>
<div aria-colcount=".5">x</div>
<div aria-colcount="1.5">x</div>
<div aria-colcount="1e-2">x</div>
<div aria-colcount="1e400">x</div>
<div aria-colcount="-Infinity">x</div>
<div aria-colcount="Infinity">x</div>
<div aria-colcount="infinity">x</div>
<div aria-colcount="NaN">x</div>
<div aria-colcount="-0x1">x</div>
<div aria-colcount="1_000">x</div>
<div aria-colcount="1n">x</div>
<div aria-colcount="1,5">x</div>
<div aria-colcount="1 2">x</div>
<div aria-colcount="٧">x</div>
<div aria-colcount="abc">x</div>
<div aria-colcount="true">x</div>
<div aria-colcount>x</div>
<div aria-colcount=''>x</div>
<div aria-colcount=true>x</div>
<div ARIA-COLCOUNT="nope">x</div>
