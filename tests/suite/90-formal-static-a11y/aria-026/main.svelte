<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div aria-labelledby="">x</div>
<div aria-labelledby="true">x</div>
<div aria-labelledby="false">x</div>
<div aria-labelledby="mixed">x</div>
<div aria-labelledby="TRUE">x</div>
<div aria-labelledby="0">x</div>
<div aria-labelledby="1">x</div>
<div aria-labelledby="-1">x</div>
<div aria-labelledby="2.0">x</div>
<div aria-labelledby="1.5">x</div>
<div aria-labelledby="1e2">x</div>
<div aria-labelledby=" 0x1F ">x</div>
<div aria-labelledby="Infinity">x</div>
<div aria-labelledby="abc">x</div>
<div aria-labelledby="page">x</div>
<div aria-labelledby="PAGE">x</div>
<div aria-labelledby="copy move">x</div>
<div aria-labelledby=" copy">x</div>
<div aria-labelledby="copy  move">x</div>
<div aria-labelledby="additions text">x</div>
<div aria-labelledby="inline">x</div>
<div aria-labelledby="x y">x</div>
<div aria-labelledby="ﬃ">x</div>
<div aria-labelledby="İnline">x</div>
<div aria-labelledby="linK">x</div>
<div aria-labelledby>x</div>
<div aria-labelledby={x}>x</div>
