<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-valuemin="">x</div>
<div aria-valuemin="infinity">x</div>
<div aria-valuemin="NaN">x</div>
<div aria-valuemin="-0x1">x</div>
<div aria-valuemin="1_000">x</div>
<div aria-valuemin="1n">x</div>
<div aria-valuemin="1,5">x</div>
<div aria-valuemin="1 2">x</div>
<div aria-valuemin="٧">x</div>
<div aria-valuemin="abc">x</div>
<div aria-valuemin="true">x</div>
<div aria-valuemin>x</div>
<div aria-valuemin=''>x</div>
<div aria-valuemin=true>x</div>
<div ARIA-VALUEMIN="nope">x</div>
