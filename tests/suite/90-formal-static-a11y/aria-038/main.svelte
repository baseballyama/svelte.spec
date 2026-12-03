<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div aria-relevant="">x</div>
<div aria-relevant="true">x</div>
<div aria-relevant="false">x</div>
<div aria-relevant="mixed">x</div>
<div aria-relevant="TRUE">x</div>
<div aria-relevant="0">x</div>
<div aria-relevant="1">x</div>
<div aria-relevant="-1">x</div>
<div aria-relevant="2.0">x</div>
<div aria-relevant="1.5">x</div>
<div aria-relevant="1e2">x</div>
<div aria-relevant=" 0x1F ">x</div>
<div aria-relevant="Infinity">x</div>
<div aria-relevant="abc">x</div>
<div aria-relevant="page">x</div>
<div aria-relevant="PAGE">x</div>
<div aria-relevant="copy move">x</div>
<div aria-relevant=" copy">x</div>
<div aria-relevant="copy  move">x</div>
<div aria-relevant="additions text">x</div>
<div aria-relevant="inline">x</div>
<div aria-relevant="x y">x</div>
<div aria-relevant="ﬃ">x</div>
<div aria-relevant="İnline">x</div>
<div aria-relevant="linK">x</div>
<div aria-relevant>x</div>
<div aria-relevant={x}>x</div>
