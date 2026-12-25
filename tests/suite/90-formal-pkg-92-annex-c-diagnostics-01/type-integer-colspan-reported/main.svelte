<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-colspan="">x</div>
<div aria-colspan=".5">x</div>
<div aria-colspan="1.5">x</div>
<div aria-colspan="1e-2">x</div>
<div aria-colspan="1e400">x</div>
<div aria-colspan="-Infinity">x</div>
<div aria-colspan="Infinity">x</div>
<div aria-colspan="infinity">x</div>
<div aria-colspan="NaN">x</div>
<div aria-colspan="-0x1">x</div>
<div aria-colspan="1_000">x</div>
<div aria-colspan="1n">x</div>
<div aria-colspan="1,5">x</div>
<div aria-colspan="1 2">x</div>
<div aria-colspan="٧">x</div>
<div aria-colspan="abc">x</div>
<div aria-colspan="true">x</div>
<div aria-colspan>x</div>
<div aria-colspan=''>x</div>
<div aria-colspan=true>x</div>
<div ARIA-COLSPAN="nope">x</div>
