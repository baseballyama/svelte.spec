<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div aria-readonly="">x</div>
<div aria-readonly="true">x</div>
<div aria-readonly="false">x</div>
<div aria-readonly="mixed">x</div>
<div aria-readonly="TRUE">x</div>
<div aria-readonly="0">x</div>
<div aria-readonly="1">x</div>
<div aria-readonly="-1">x</div>
<div aria-readonly="2.0">x</div>
<div aria-readonly="1.5">x</div>
<div aria-readonly="1e2">x</div>
<div aria-readonly=" 0x1F ">x</div>
<div aria-readonly="Infinity">x</div>
<div aria-readonly="abc">x</div>
<div aria-readonly="page">x</div>
<div aria-readonly="PAGE">x</div>
<div aria-readonly="copy move">x</div>
<div aria-readonly=" copy">x</div>
<div aria-readonly="copy  move">x</div>
<div aria-readonly="additions text">x</div>
<div aria-readonly="inline">x</div>
<div aria-readonly="x y">x</div>
<div aria-readonly="ﬃ">x</div>
<div aria-readonly="İnline">x</div>
<div aria-readonly="linK">x</div>
<div aria-readonly>x</div>
<div aria-readonly={x}>x</div>
