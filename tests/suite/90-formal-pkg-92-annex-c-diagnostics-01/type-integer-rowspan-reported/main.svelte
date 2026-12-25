<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-rowspan="">x</div>
<div aria-rowspan=".5">x</div>
<div aria-rowspan="1.5">x</div>
<div aria-rowspan="1e-2">x</div>
<div aria-rowspan="1e400">x</div>
<div aria-rowspan="-Infinity">x</div>
<div aria-rowspan="Infinity">x</div>
<div aria-rowspan="infinity">x</div>
<div aria-rowspan="NaN">x</div>
<div aria-rowspan="-0x1">x</div>
<div aria-rowspan="1_000">x</div>
<div aria-rowspan="1n">x</div>
<div aria-rowspan="1,5">x</div>
<div aria-rowspan="1 2">x</div>
<div aria-rowspan="٧">x</div>
<div aria-rowspan="abc">x</div>
<div aria-rowspan="true">x</div>
<div aria-rowspan>x</div>
<div aria-rowspan=''>x</div>
<div aria-rowspan=true>x</div>
<div ARIA-ROWSPAN="nope">x</div>
