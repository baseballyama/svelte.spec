<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div aria-disabled="">x</div>
<div aria-disabled="true">x</div>
<div aria-disabled="false">x</div>
<div aria-disabled="mixed">x</div>
<div aria-disabled="TRUE">x</div>
<div aria-disabled="0">x</div>
<div aria-disabled="1">x</div>
<div aria-disabled="-1">x</div>
<div aria-disabled="2.0">x</div>
<div aria-disabled="1.5">x</div>
<div aria-disabled="1e2">x</div>
<div aria-disabled=" 0x1F ">x</div>
<div aria-disabled="Infinity">x</div>
<div aria-disabled="abc">x</div>
<div aria-disabled="page">x</div>
<div aria-disabled="PAGE">x</div>
<div aria-disabled="copy move">x</div>
<div aria-disabled=" copy">x</div>
<div aria-disabled="copy  move">x</div>
<div aria-disabled="additions text">x</div>
<div aria-disabled="inline">x</div>
<div aria-disabled="x y">x</div>
<div aria-disabled="ﬃ">x</div>
<div aria-disabled="İnline">x</div>
<div aria-disabled="linK">x</div>
<div aria-disabled>x</div>
<div aria-disabled={x}>x</div>
