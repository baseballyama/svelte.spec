<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div aria-level="">x</div>
<div aria-level="true">x</div>
<div aria-level="false">x</div>
<div aria-level="mixed">x</div>
<div aria-level="TRUE">x</div>
<div aria-level="0">x</div>
<div aria-level="1">x</div>
<div aria-level="-1">x</div>
<div aria-level="2.0">x</div>
<div aria-level="1.5">x</div>
<div aria-level="1e2">x</div>
<div aria-level=" 0x1F ">x</div>
<div aria-level="Infinity">x</div>
<div aria-level="abc">x</div>
<div aria-level="page">x</div>
<div aria-level="PAGE">x</div>
<div aria-level="copy move">x</div>
<div aria-level=" copy">x</div>
<div aria-level="copy  move">x</div>
<div aria-level="additions text">x</div>
<div aria-level="inline">x</div>
<div aria-level="x y">x</div>
<div aria-level="ﬃ">x</div>
<div aria-level="İnline">x</div>
<div aria-level="linK">x</div>
<div aria-level>x</div>
<div aria-level={x}>x</div>
