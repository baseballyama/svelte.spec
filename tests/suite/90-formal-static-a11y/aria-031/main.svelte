<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div aria-multiselectable="">x</div>
<div aria-multiselectable="true">x</div>
<div aria-multiselectable="false">x</div>
<div aria-multiselectable="mixed">x</div>
<div aria-multiselectable="TRUE">x</div>
<div aria-multiselectable="0">x</div>
<div aria-multiselectable="1">x</div>
<div aria-multiselectable="-1">x</div>
<div aria-multiselectable="2.0">x</div>
<div aria-multiselectable="1.5">x</div>
<div aria-multiselectable="1e2">x</div>
<div aria-multiselectable=" 0x1F ">x</div>
<div aria-multiselectable="Infinity">x</div>
<div aria-multiselectable="abc">x</div>
<div aria-multiselectable="page">x</div>
<div aria-multiselectable="PAGE">x</div>
<div aria-multiselectable="copy move">x</div>
<div aria-multiselectable=" copy">x</div>
<div aria-multiselectable="copy  move">x</div>
<div aria-multiselectable="additions text">x</div>
<div aria-multiselectable="inline">x</div>
<div aria-multiselectable="x y">x</div>
<div aria-multiselectable="ﬃ">x</div>
<div aria-multiselectable="İnline">x</div>
<div aria-multiselectable="linK">x</div>
<div aria-multiselectable>x</div>
<div aria-multiselectable={x}>x</div>
