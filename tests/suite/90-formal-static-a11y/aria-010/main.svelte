<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div aria-controls="">x</div>
<div aria-controls="true">x</div>
<div aria-controls="false">x</div>
<div aria-controls="mixed">x</div>
<div aria-controls="TRUE">x</div>
<div aria-controls="0">x</div>
<div aria-controls="1">x</div>
<div aria-controls="-1">x</div>
<div aria-controls="2.0">x</div>
<div aria-controls="1.5">x</div>
<div aria-controls="1e2">x</div>
<div aria-controls=" 0x1F ">x</div>
<div aria-controls="Infinity">x</div>
<div aria-controls="abc">x</div>
<div aria-controls="page">x</div>
<div aria-controls="PAGE">x</div>
<div aria-controls="copy move">x</div>
<div aria-controls=" copy">x</div>
<div aria-controls="copy  move">x</div>
<div aria-controls="additions text">x</div>
<div aria-controls="inline">x</div>
<div aria-controls="x y">x</div>
<div aria-controls="ﬃ">x</div>
<div aria-controls="İnline">x</div>
<div aria-controls="linK">x</div>
<div aria-controls>x</div>
<div aria-controls={x}>x</div>
