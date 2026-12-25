<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-posinset="">x</div>
<div aria-posinset=".5">x</div>
<div aria-posinset="1.5">x</div>
<div aria-posinset="1e-2">x</div>
<div aria-posinset="1e400">x</div>
<div aria-posinset="-Infinity">x</div>
<div aria-posinset="Infinity">x</div>
<div aria-posinset="infinity">x</div>
<div aria-posinset="NaN">x</div>
<div aria-posinset="-0x1">x</div>
<div aria-posinset="1_000">x</div>
<div aria-posinset="1n">x</div>
<div aria-posinset="1,5">x</div>
<div aria-posinset="1 2">x</div>
<div aria-posinset="٧">x</div>
<div aria-posinset="abc">x</div>
<div aria-posinset="true">x</div>
<div aria-posinset>x</div>
<div aria-posinset=''>x</div>
<div aria-posinset=true>x</div>
<div ARIA-POSINSET="nope">x</div>
