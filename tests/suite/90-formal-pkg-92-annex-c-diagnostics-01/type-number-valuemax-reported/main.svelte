<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-valuemax="">x</div>
<div aria-valuemax="infinity">x</div>
<div aria-valuemax="NaN">x</div>
<div aria-valuemax="-0x1">x</div>
<div aria-valuemax="1_000">x</div>
<div aria-valuemax="1n">x</div>
<div aria-valuemax="1,5">x</div>
<div aria-valuemax="1 2">x</div>
<div aria-valuemax="٧">x</div>
<div aria-valuemax="abc">x</div>
<div aria-valuemax="true">x</div>
<div aria-valuemax>x</div>
<div aria-valuemax=''>x</div>
<div aria-valuemax=true>x</div>
<div ARIA-VALUEMAX="nope">x</div>
