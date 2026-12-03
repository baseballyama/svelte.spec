<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div aria-pressed="">x</div>
<div aria-pressed="true">x</div>
<div aria-pressed="false">x</div>
<div aria-pressed="mixed">x</div>
<div aria-pressed="TRUE">x</div>
<div aria-pressed="0">x</div>
<div aria-pressed="1">x</div>
<div aria-pressed="-1">x</div>
<div aria-pressed="2.0">x</div>
<div aria-pressed="1.5">x</div>
<div aria-pressed="1e2">x</div>
<div aria-pressed=" 0x1F ">x</div>
<div aria-pressed="Infinity">x</div>
<div aria-pressed="abc">x</div>
<div aria-pressed="page">x</div>
<div aria-pressed="PAGE">x</div>
<div aria-pressed="copy move">x</div>
<div aria-pressed=" copy">x</div>
<div aria-pressed="copy  move">x</div>
<div aria-pressed="additions text">x</div>
<div aria-pressed="inline">x</div>
<div aria-pressed="x y">x</div>
<div aria-pressed="ﬃ">x</div>
<div aria-pressed="İnline">x</div>
<div aria-pressed="linK">x</div>
<div aria-pressed>x</div>
<div aria-pressed={x}>x</div>
