<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div aria-required="">x</div>
<div aria-required="true">x</div>
<div aria-required="false">x</div>
<div aria-required="mixed">x</div>
<div aria-required="TRUE">x</div>
<div aria-required="0">x</div>
<div aria-required="1">x</div>
<div aria-required="-1">x</div>
<div aria-required="2.0">x</div>
<div aria-required="1.5">x</div>
<div aria-required="1e2">x</div>
<div aria-required=" 0x1F ">x</div>
<div aria-required="Infinity">x</div>
<div aria-required="abc">x</div>
<div aria-required="page">x</div>
<div aria-required="PAGE">x</div>
<div aria-required="copy move">x</div>
<div aria-required=" copy">x</div>
<div aria-required="copy  move">x</div>
<div aria-required="additions text">x</div>
<div aria-required="inline">x</div>
<div aria-required="x y">x</div>
<div aria-required="ﬃ">x</div>
<div aria-required="İnline">x</div>
<div aria-required="linK">x</div>
<div aria-required>x</div>
<div aria-required={x}>x</div>
