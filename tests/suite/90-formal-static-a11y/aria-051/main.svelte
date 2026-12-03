<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div aria-labeledby="">x</div>
<div aria-labeledby="true">x</div>
<div aria-labeledby="false">x</div>
<div aria-labeledby="mixed">x</div>
<div aria-labeledby="TRUE">x</div>
<div aria-labeledby="0">x</div>
<div aria-labeledby="1">x</div>
<div aria-labeledby="-1">x</div>
<div aria-labeledby="2.0">x</div>
<div aria-labeledby="1.5">x</div>
<div aria-labeledby="1e2">x</div>
<div aria-labeledby=" 0x1F ">x</div>
<div aria-labeledby="Infinity">x</div>
<div aria-labeledby="abc">x</div>
<div aria-labeledby="page">x</div>
<div aria-labeledby="PAGE">x</div>
<div aria-labeledby="copy move">x</div>
<div aria-labeledby=" copy">x</div>
<div aria-labeledby="copy  move">x</div>
<div aria-labeledby="additions text">x</div>
<div aria-labeledby="inline">x</div>
<div aria-labeledby="x y">x</div>
<div aria-labeledby="ﬃ">x</div>
<div aria-labeledby="İnline">x</div>
<div aria-labeledby="linK">x</div>
<div aria-labeledby>x</div>
<div aria-labeledby={x}>x</div>
