<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-setsize="">x</div>
<div aria-setsize=".5">x</div>
<div aria-setsize="1.5">x</div>
<div aria-setsize="1e-2">x</div>
<div aria-setsize="1e400">x</div>
<div aria-setsize="-Infinity">x</div>
<div aria-setsize="Infinity">x</div>
<div aria-setsize="infinity">x</div>
<div aria-setsize="NaN">x</div>
<div aria-setsize="-0x1">x</div>
<div aria-setsize="1_000">x</div>
<div aria-setsize="1n">x</div>
<div aria-setsize="1,5">x</div>
<div aria-setsize="1 2">x</div>
<div aria-setsize="٧">x</div>
<div aria-setsize="abc">x</div>
<div aria-setsize="true">x</div>
<div aria-setsize>x</div>
<div aria-setsize=''>x</div>
<div aria-setsize=true>x</div>
<div ARIA-SETSIZE="nope">x</div>
