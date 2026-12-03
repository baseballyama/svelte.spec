<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div aria-live="">x</div>
<div aria-live="true">x</div>
<div aria-live="false">x</div>
<div aria-live="mixed">x</div>
<div aria-live="TRUE">x</div>
<div aria-live="0">x</div>
<div aria-live="1">x</div>
<div aria-live="-1">x</div>
<div aria-live="2.0">x</div>
<div aria-live="1.5">x</div>
<div aria-live="1e2">x</div>
<div aria-live=" 0x1F ">x</div>
<div aria-live="Infinity">x</div>
<div aria-live="abc">x</div>
<div aria-live="page">x</div>
<div aria-live="PAGE">x</div>
<div aria-live="copy move">x</div>
<div aria-live=" copy">x</div>
<div aria-live="copy  move">x</div>
<div aria-live="additions text">x</div>
<div aria-live="inline">x</div>
<div aria-live="x y">x</div>
<div aria-live="ﬃ">x</div>
<div aria-live="İnline">x</div>
<div aria-live="linK">x</div>
<div aria-live>x</div>
<div aria-live={x}>x</div>
