<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div aria-describedby="">x</div>
<div aria-describedby="true">x</div>
<div aria-describedby="false">x</div>
<div aria-describedby="mixed">x</div>
<div aria-describedby="TRUE">x</div>
<div aria-describedby="0">x</div>
<div aria-describedby="1">x</div>
<div aria-describedby="-1">x</div>
<div aria-describedby="2.0">x</div>
<div aria-describedby="1.5">x</div>
<div aria-describedby="1e2">x</div>
<div aria-describedby=" 0x1F ">x</div>
<div aria-describedby="Infinity">x</div>
<div aria-describedby="abc">x</div>
<div aria-describedby="page">x</div>
<div aria-describedby="PAGE">x</div>
<div aria-describedby="copy move">x</div>
<div aria-describedby=" copy">x</div>
<div aria-describedby="copy  move">x</div>
<div aria-describedby="additions text">x</div>
<div aria-describedby="inline">x</div>
<div aria-describedby="x y">x</div>
<div aria-describedby="ﬃ">x</div>
<div aria-describedby="İnline">x</div>
<div aria-describedby="linK">x</div>
<div aria-describedby>x</div>
<div aria-describedby={x}>x</div>
