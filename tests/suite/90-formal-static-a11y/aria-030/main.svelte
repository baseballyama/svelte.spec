<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div aria-multiline="">x</div>
<div aria-multiline="true">x</div>
<div aria-multiline="false">x</div>
<div aria-multiline="mixed">x</div>
<div aria-multiline="TRUE">x</div>
<div aria-multiline="0">x</div>
<div aria-multiline="1">x</div>
<div aria-multiline="-1">x</div>
<div aria-multiline="2.0">x</div>
<div aria-multiline="1.5">x</div>
<div aria-multiline="1e2">x</div>
<div aria-multiline=" 0x1F ">x</div>
<div aria-multiline="Infinity">x</div>
<div aria-multiline="abc">x</div>
<div aria-multiline="page">x</div>
<div aria-multiline="PAGE">x</div>
<div aria-multiline="copy move">x</div>
<div aria-multiline=" copy">x</div>
<div aria-multiline="copy  move">x</div>
<div aria-multiline="additions text">x</div>
<div aria-multiline="inline">x</div>
<div aria-multiline="x y">x</div>
<div aria-multiline="ﬃ">x</div>
<div aria-multiline="İnline">x</div>
<div aria-multiline="linK">x</div>
<div aria-multiline>x</div>
<div aria-multiline={x}>x</div>
