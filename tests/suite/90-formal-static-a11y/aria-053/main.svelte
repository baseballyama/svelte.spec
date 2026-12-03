<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div ARIA-HIDDEN="">x</div>
<div ARIA-HIDDEN="true">x</div>
<div ARIA-HIDDEN="false">x</div>
<div ARIA-HIDDEN="mixed">x</div>
<div ARIA-HIDDEN="TRUE">x</div>
<div ARIA-HIDDEN="0">x</div>
<div ARIA-HIDDEN="1">x</div>
<div ARIA-HIDDEN="-1">x</div>
<div ARIA-HIDDEN="2.0">x</div>
<div ARIA-HIDDEN="1.5">x</div>
<div ARIA-HIDDEN="1e2">x</div>
<div ARIA-HIDDEN=" 0x1F ">x</div>
<div ARIA-HIDDEN="Infinity">x</div>
<div ARIA-HIDDEN="abc">x</div>
<div ARIA-HIDDEN="page">x</div>
<div ARIA-HIDDEN="PAGE">x</div>
<div ARIA-HIDDEN="copy move">x</div>
<div ARIA-HIDDEN=" copy">x</div>
<div ARIA-HIDDEN="copy  move">x</div>
<div ARIA-HIDDEN="additions text">x</div>
<div ARIA-HIDDEN="inline">x</div>
<div ARIA-HIDDEN="x y">x</div>
<div ARIA-HIDDEN="ﬃ">x</div>
<div ARIA-HIDDEN="İnline">x</div>
<div ARIA-HIDDEN="linK">x</div>
<div ARIA-HIDDEN>x</div>
<div ARIA-HIDDEN={x}>x</div>
