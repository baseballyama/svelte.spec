<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div aria-rowcount="">x</div>
<div aria-rowcount="true">x</div>
<div aria-rowcount="false">x</div>
<div aria-rowcount="mixed">x</div>
<div aria-rowcount="TRUE">x</div>
<div aria-rowcount="0">x</div>
<div aria-rowcount="1">x</div>
<div aria-rowcount="-1">x</div>
<div aria-rowcount="2.0">x</div>
<div aria-rowcount="1.5">x</div>
<div aria-rowcount="1e2">x</div>
<div aria-rowcount=" 0x1F ">x</div>
<div aria-rowcount="Infinity">x</div>
<div aria-rowcount="abc">x</div>
<div aria-rowcount="page">x</div>
<div aria-rowcount="PAGE">x</div>
<div aria-rowcount="copy move">x</div>
<div aria-rowcount=" copy">x</div>
<div aria-rowcount="copy  move">x</div>
<div aria-rowcount="additions text">x</div>
<div aria-rowcount="inline">x</div>
<div aria-rowcount="x y">x</div>
<div aria-rowcount="ﬃ">x</div>
<div aria-rowcount="İnline">x</div>
<div aria-rowcount="linK">x</div>
<div aria-rowcount>x</div>
<div aria-rowcount={x}>x</div>
