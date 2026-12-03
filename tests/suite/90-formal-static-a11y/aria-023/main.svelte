<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div aria-invalid="">x</div>
<div aria-invalid="true">x</div>
<div aria-invalid="false">x</div>
<div aria-invalid="mixed">x</div>
<div aria-invalid="TRUE">x</div>
<div aria-invalid="0">x</div>
<div aria-invalid="1">x</div>
<div aria-invalid="-1">x</div>
<div aria-invalid="2.0">x</div>
<div aria-invalid="1.5">x</div>
<div aria-invalid="1e2">x</div>
<div aria-invalid=" 0x1F ">x</div>
<div aria-invalid="Infinity">x</div>
<div aria-invalid="abc">x</div>
<div aria-invalid="page">x</div>
<div aria-invalid="PAGE">x</div>
<div aria-invalid="copy move">x</div>
<div aria-invalid=" copy">x</div>
<div aria-invalid="copy  move">x</div>
<div aria-invalid="additions text">x</div>
<div aria-invalid="inline">x</div>
<div aria-invalid="x y">x</div>
<div aria-invalid="ﬃ">x</div>
<div aria-invalid="İnline">x</div>
<div aria-invalid="linK">x</div>
<div aria-invalid>x</div>
<div aria-invalid={x}>x</div>
