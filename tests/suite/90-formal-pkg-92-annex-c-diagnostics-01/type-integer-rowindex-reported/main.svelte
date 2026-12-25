<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-rowindex="">x</div>
<div aria-rowindex=".5">x</div>
<div aria-rowindex="1.5">x</div>
<div aria-rowindex="1e-2">x</div>
<div aria-rowindex="1e400">x</div>
<div aria-rowindex="-Infinity">x</div>
<div aria-rowindex="Infinity">x</div>
<div aria-rowindex="infinity">x</div>
<div aria-rowindex="NaN">x</div>
<div aria-rowindex="-0x1">x</div>
<div aria-rowindex="1_000">x</div>
<div aria-rowindex="1n">x</div>
<div aria-rowindex="1,5">x</div>
<div aria-rowindex="1 2">x</div>
<div aria-rowindex="٧">x</div>
<div aria-rowindex="abc">x</div>
<div aria-rowindex="true">x</div>
<div aria-rowindex>x</div>
<div aria-rowindex=''>x</div>
<div aria-rowindex=true>x</div>
<div ARIA-ROWINDEX="nope">x</div>
