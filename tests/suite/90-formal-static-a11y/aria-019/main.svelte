<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div aria-flowto="">x</div>
<div aria-flowto="true">x</div>
<div aria-flowto="false">x</div>
<div aria-flowto="mixed">x</div>
<div aria-flowto="TRUE">x</div>
<div aria-flowto="0">x</div>
<div aria-flowto="1">x</div>
<div aria-flowto="-1">x</div>
<div aria-flowto="2.0">x</div>
<div aria-flowto="1.5">x</div>
<div aria-flowto="1e2">x</div>
<div aria-flowto=" 0x1F ">x</div>
<div aria-flowto="Infinity">x</div>
<div aria-flowto="abc">x</div>
<div aria-flowto="page">x</div>
<div aria-flowto="PAGE">x</div>
<div aria-flowto="copy move">x</div>
<div aria-flowto=" copy">x</div>
<div aria-flowto="copy  move">x</div>
<div aria-flowto="additions text">x</div>
<div aria-flowto="inline">x</div>
<div aria-flowto="x y">x</div>
<div aria-flowto="ﬃ">x</div>
<div aria-flowto="İnline">x</div>
<div aria-flowto="linK">x</div>
<div aria-flowto>x</div>
<div aria-flowto={x}>x</div>
