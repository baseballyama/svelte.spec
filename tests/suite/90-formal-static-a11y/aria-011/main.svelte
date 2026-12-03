<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div aria-current="">x</div>
<div aria-current="true">x</div>
<div aria-current="false">x</div>
<div aria-current="mixed">x</div>
<div aria-current="TRUE">x</div>
<div aria-current="0">x</div>
<div aria-current="1">x</div>
<div aria-current="-1">x</div>
<div aria-current="2.0">x</div>
<div aria-current="1.5">x</div>
<div aria-current="1e2">x</div>
<div aria-current=" 0x1F ">x</div>
<div aria-current="Infinity">x</div>
<div aria-current="abc">x</div>
<div aria-current="page">x</div>
<div aria-current="PAGE">x</div>
<div aria-current="copy move">x</div>
<div aria-current=" copy">x</div>
<div aria-current="copy  move">x</div>
<div aria-current="additions text">x</div>
<div aria-current="inline">x</div>
<div aria-current="x y">x</div>
<div aria-current="ﬃ">x</div>
<div aria-current="İnline">x</div>
<div aria-current="linK">x</div>
<div aria-current>x</div>
<div aria-current={x}>x</div>
