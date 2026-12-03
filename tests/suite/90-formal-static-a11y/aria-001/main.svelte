<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div aria-atomic="">x</div>
<div aria-atomic="true">x</div>
<div aria-atomic="false">x</div>
<div aria-atomic="mixed">x</div>
<div aria-atomic="TRUE">x</div>
<div aria-atomic="0">x</div>
<div aria-atomic="1">x</div>
<div aria-atomic="-1">x</div>
<div aria-atomic="2.0">x</div>
<div aria-atomic="1.5">x</div>
<div aria-atomic="1e2">x</div>
<div aria-atomic=" 0x1F ">x</div>
<div aria-atomic="Infinity">x</div>
<div aria-atomic="abc">x</div>
<div aria-atomic="page">x</div>
<div aria-atomic="PAGE">x</div>
<div aria-atomic="copy move">x</div>
<div aria-atomic=" copy">x</div>
<div aria-atomic="copy  move">x</div>
<div aria-atomic="additions text">x</div>
<div aria-atomic="inline">x</div>
<div aria-atomic="x y">x</div>
<div aria-atomic="ﬃ">x</div>
<div aria-atomic="İnline">x</div>
<div aria-atomic="linK">x</div>
<div aria-atomic>x</div>
<div aria-atomic={x}>x</div>
