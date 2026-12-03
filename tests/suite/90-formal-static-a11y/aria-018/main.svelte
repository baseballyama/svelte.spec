<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div aria-expanded="">x</div>
<div aria-expanded="true">x</div>
<div aria-expanded="false">x</div>
<div aria-expanded="mixed">x</div>
<div aria-expanded="TRUE">x</div>
<div aria-expanded="0">x</div>
<div aria-expanded="1">x</div>
<div aria-expanded="-1">x</div>
<div aria-expanded="2.0">x</div>
<div aria-expanded="1.5">x</div>
<div aria-expanded="1e2">x</div>
<div aria-expanded=" 0x1F ">x</div>
<div aria-expanded="Infinity">x</div>
<div aria-expanded="abc">x</div>
<div aria-expanded="page">x</div>
<div aria-expanded="PAGE">x</div>
<div aria-expanded="copy move">x</div>
<div aria-expanded=" copy">x</div>
<div aria-expanded="copy  move">x</div>
<div aria-expanded="additions text">x</div>
<div aria-expanded="inline">x</div>
<div aria-expanded="x y">x</div>
<div aria-expanded="ﬃ">x</div>
<div aria-expanded="İnline">x</div>
<div aria-expanded="linK">x</div>
<div aria-expanded>x</div>
<div aria-expanded={x}>x</div>
