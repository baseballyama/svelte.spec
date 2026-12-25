<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-level="">x</div>
<div aria-level=".5">x</div>
<div aria-level="1.5">x</div>
<div aria-level="1e-2">x</div>
<div aria-level="1e400">x</div>
<div aria-level="-Infinity">x</div>
<div aria-level="Infinity">x</div>
<div aria-level="infinity">x</div>
<div aria-level="NaN">x</div>
<div aria-level="-0x1">x</div>
<div aria-level="1_000">x</div>
<div aria-level="1n">x</div>
<div aria-level="1,5">x</div>
<div aria-level="1 2">x</div>
<div aria-level="٧">x</div>
<div aria-level="abc">x</div>
<div aria-level="true">x</div>
<div aria-level>x</div>
<div aria-level=''>x</div>
<div aria-level=true>x</div>
<div ARIA-LEVEL="nope">x</div>
