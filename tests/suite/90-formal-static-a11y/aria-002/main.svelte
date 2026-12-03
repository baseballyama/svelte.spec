<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div aria-autocomplete="">x</div>
<div aria-autocomplete="true">x</div>
<div aria-autocomplete="false">x</div>
<div aria-autocomplete="mixed">x</div>
<div aria-autocomplete="TRUE">x</div>
<div aria-autocomplete="0">x</div>
<div aria-autocomplete="1">x</div>
<div aria-autocomplete="-1">x</div>
<div aria-autocomplete="2.0">x</div>
<div aria-autocomplete="1.5">x</div>
<div aria-autocomplete="1e2">x</div>
<div aria-autocomplete=" 0x1F ">x</div>
<div aria-autocomplete="Infinity">x</div>
<div aria-autocomplete="abc">x</div>
<div aria-autocomplete="page">x</div>
<div aria-autocomplete="PAGE">x</div>
<div aria-autocomplete="copy move">x</div>
<div aria-autocomplete=" copy">x</div>
<div aria-autocomplete="copy  move">x</div>
<div aria-autocomplete="additions text">x</div>
<div aria-autocomplete="inline">x</div>
<div aria-autocomplete="x y">x</div>
<div aria-autocomplete="ﬃ">x</div>
<div aria-autocomplete="İnline">x</div>
<div aria-autocomplete="linK">x</div>
<div aria-autocomplete>x</div>
<div aria-autocomplete={x}>x</div>
