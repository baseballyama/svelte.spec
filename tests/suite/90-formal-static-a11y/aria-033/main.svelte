<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div aria-owns="">x</div>
<div aria-owns="true">x</div>
<div aria-owns="false">x</div>
<div aria-owns="mixed">x</div>
<div aria-owns="TRUE">x</div>
<div aria-owns="0">x</div>
<div aria-owns="1">x</div>
<div aria-owns="-1">x</div>
<div aria-owns="2.0">x</div>
<div aria-owns="1.5">x</div>
<div aria-owns="1e2">x</div>
<div aria-owns=" 0x1F ">x</div>
<div aria-owns="Infinity">x</div>
<div aria-owns="abc">x</div>
<div aria-owns="page">x</div>
<div aria-owns="PAGE">x</div>
<div aria-owns="copy move">x</div>
<div aria-owns=" copy">x</div>
<div aria-owns="copy  move">x</div>
<div aria-owns="additions text">x</div>
<div aria-owns="inline">x</div>
<div aria-owns="x y">x</div>
<div aria-owns="ﬃ">x</div>
<div aria-owns="İnline">x</div>
<div aria-owns="linK">x</div>
<div aria-owns>x</div>
<div aria-owns={x}>x</div>
