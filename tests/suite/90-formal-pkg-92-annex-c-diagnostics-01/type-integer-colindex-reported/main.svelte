<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-colindex="">x</div>
<div aria-colindex=".5">x</div>
<div aria-colindex="1.5">x</div>
<div aria-colindex="1e-2">x</div>
<div aria-colindex="1e400">x</div>
<div aria-colindex="-Infinity">x</div>
<div aria-colindex="Infinity">x</div>
<div aria-colindex="infinity">x</div>
<div aria-colindex="NaN">x</div>
<div aria-colindex="-0x1">x</div>
<div aria-colindex="1_000">x</div>
<div aria-colindex="1n">x</div>
<div aria-colindex="1,5">x</div>
<div aria-colindex="1 2">x</div>
<div aria-colindex="٧">x</div>
<div aria-colindex="abc">x</div>
<div aria-colindex="true">x</div>
<div aria-colindex>x</div>
<div aria-colindex=''>x</div>
<div aria-colindex=true>x</div>
<div ARIA-COLINDEX="nope">x</div>
