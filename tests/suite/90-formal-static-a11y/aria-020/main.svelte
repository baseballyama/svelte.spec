<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div aria-grabbed="">x</div>
<div aria-grabbed="true">x</div>
<div aria-grabbed="false">x</div>
<div aria-grabbed="mixed">x</div>
<div aria-grabbed="TRUE">x</div>
<div aria-grabbed="0">x</div>
<div aria-grabbed="1">x</div>
<div aria-grabbed="-1">x</div>
<div aria-grabbed="2.0">x</div>
<div aria-grabbed="1.5">x</div>
<div aria-grabbed="1e2">x</div>
<div aria-grabbed=" 0x1F ">x</div>
<div aria-grabbed="Infinity">x</div>
<div aria-grabbed="abc">x</div>
<div aria-grabbed="page">x</div>
<div aria-grabbed="PAGE">x</div>
<div aria-grabbed="copy move">x</div>
<div aria-grabbed=" copy">x</div>
<div aria-grabbed="copy  move">x</div>
<div aria-grabbed="additions text">x</div>
<div aria-grabbed="inline">x</div>
<div aria-grabbed="x y">x</div>
<div aria-grabbed="ﬃ">x</div>
<div aria-grabbed="İnline">x</div>
<div aria-grabbed="linK">x</div>
<div aria-grabbed>x</div>
<div aria-grabbed={x}>x</div>
