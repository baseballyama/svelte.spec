<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div aria-busy="">x</div>
<div aria-busy="true">x</div>
<div aria-busy="false">x</div>
<div aria-busy="mixed">x</div>
<div aria-busy="TRUE">x</div>
<div aria-busy="0">x</div>
<div aria-busy="1">x</div>
<div aria-busy="-1">x</div>
<div aria-busy="2.0">x</div>
<div aria-busy="1.5">x</div>
<div aria-busy="1e2">x</div>
<div aria-busy=" 0x1F ">x</div>
<div aria-busy="Infinity">x</div>
<div aria-busy="abc">x</div>
<div aria-busy="page">x</div>
<div aria-busy="PAGE">x</div>
<div aria-busy="copy move">x</div>
<div aria-busy=" copy">x</div>
<div aria-busy="copy  move">x</div>
<div aria-busy="additions text">x</div>
<div aria-busy="inline">x</div>
<div aria-busy="x y">x</div>
<div aria-busy="ﬃ">x</div>
<div aria-busy="İnline">x</div>
<div aria-busy="linK">x</div>
<div aria-busy>x</div>
<div aria-busy={x}>x</div>
