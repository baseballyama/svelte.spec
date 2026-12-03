<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div aria-hidden="">x</div>
<div aria-hidden="true">x</div>
<div aria-hidden="false">x</div>
<div aria-hidden="mixed">x</div>
<div aria-hidden="TRUE">x</div>
<div aria-hidden="0">x</div>
<div aria-hidden="1">x</div>
<div aria-hidden="-1">x</div>
<div aria-hidden="2.0">x</div>
<div aria-hidden="1.5">x</div>
<div aria-hidden="1e2">x</div>
<div aria-hidden=" 0x1F ">x</div>
<div aria-hidden="Infinity">x</div>
<div aria-hidden="abc">x</div>
<div aria-hidden="page">x</div>
<div aria-hidden="PAGE">x</div>
<div aria-hidden="copy move">x</div>
<div aria-hidden=" copy">x</div>
<div aria-hidden="copy  move">x</div>
<div aria-hidden="additions text">x</div>
<div aria-hidden="inline">x</div>
<div aria-hidden="x y">x</div>
<div aria-hidden="ﬃ">x</div>
<div aria-hidden="İnline">x</div>
<div aria-hidden="linK">x</div>
<div aria-hidden>x</div>
<div aria-hidden={x}>x</div>
