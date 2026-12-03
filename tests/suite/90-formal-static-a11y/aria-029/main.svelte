<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div aria-modal="">x</div>
<div aria-modal="true">x</div>
<div aria-modal="false">x</div>
<div aria-modal="mixed">x</div>
<div aria-modal="TRUE">x</div>
<div aria-modal="0">x</div>
<div aria-modal="1">x</div>
<div aria-modal="-1">x</div>
<div aria-modal="2.0">x</div>
<div aria-modal="1.5">x</div>
<div aria-modal="1e2">x</div>
<div aria-modal=" 0x1F ">x</div>
<div aria-modal="Infinity">x</div>
<div aria-modal="abc">x</div>
<div aria-modal="page">x</div>
<div aria-modal="PAGE">x</div>
<div aria-modal="copy move">x</div>
<div aria-modal=" copy">x</div>
<div aria-modal="copy  move">x</div>
<div aria-modal="additions text">x</div>
<div aria-modal="inline">x</div>
<div aria-modal="x y">x</div>
<div aria-modal="ﬃ">x</div>
<div aria-modal="İnline">x</div>
<div aria-modal="linK">x</div>
<div aria-modal>x</div>
<div aria-modal={x}>x</div>
