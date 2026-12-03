<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div aria-errormessage="">x</div>
<div aria-errormessage="true">x</div>
<div aria-errormessage="false">x</div>
<div aria-errormessage="mixed">x</div>
<div aria-errormessage="TRUE">x</div>
<div aria-errormessage="0">x</div>
<div aria-errormessage="1">x</div>
<div aria-errormessage="-1">x</div>
<div aria-errormessage="2.0">x</div>
<div aria-errormessage="1.5">x</div>
<div aria-errormessage="1e2">x</div>
<div aria-errormessage=" 0x1F ">x</div>
<div aria-errormessage="Infinity">x</div>
<div aria-errormessage="abc">x</div>
<div aria-errormessage="page">x</div>
<div aria-errormessage="PAGE">x</div>
<div aria-errormessage="copy move">x</div>
<div aria-errormessage=" copy">x</div>
<div aria-errormessage="copy  move">x</div>
<div aria-errormessage="additions text">x</div>
<div aria-errormessage="inline">x</div>
<div aria-errormessage="x y">x</div>
<div aria-errormessage="ﬃ">x</div>
<div aria-errormessage="İnline">x</div>
<div aria-errormessage="linK">x</div>
<div aria-errormessage>x</div>
<div aria-errormessage={x}>x</div>
