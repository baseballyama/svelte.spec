<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div aria-checked="">x</div>
<div aria-checked="true">x</div>
<div aria-checked="false">x</div>
<div aria-checked="mixed">x</div>
<div aria-checked="TRUE">x</div>
<div aria-checked="0">x</div>
<div aria-checked="1">x</div>
<div aria-checked="-1">x</div>
<div aria-checked="2.0">x</div>
<div aria-checked="1.5">x</div>
<div aria-checked="1e2">x</div>
<div aria-checked=" 0x1F ">x</div>
<div aria-checked="Infinity">x</div>
<div aria-checked="abc">x</div>
<div aria-checked="page">x</div>
<div aria-checked="PAGE">x</div>
<div aria-checked="copy move">x</div>
<div aria-checked=" copy">x</div>
<div aria-checked="copy  move">x</div>
<div aria-checked="additions text">x</div>
<div aria-checked="inline">x</div>
<div aria-checked="x y">x</div>
<div aria-checked="ﬃ">x</div>
<div aria-checked="İnline">x</div>
<div aria-checked="linK">x</div>
<div aria-checked>x</div>
<div aria-checked={x}>x</div>
