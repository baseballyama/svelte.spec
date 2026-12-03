<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div aria-activedescendant="">x</div>
<div aria-activedescendant="true">x</div>
<div aria-activedescendant="false">x</div>
<div aria-activedescendant="mixed">x</div>
<div aria-activedescendant="TRUE">x</div>
<div aria-activedescendant="0">x</div>
<div aria-activedescendant="1">x</div>
<div aria-activedescendant="-1">x</div>
<div aria-activedescendant="2.0">x</div>
<div aria-activedescendant="1.5">x</div>
<div aria-activedescendant="1e2">x</div>
<div aria-activedescendant=" 0x1F ">x</div>
<div aria-activedescendant="Infinity">x</div>
<div aria-activedescendant="abc">x</div>
<div aria-activedescendant="page">x</div>
<div aria-activedescendant="PAGE">x</div>
<div aria-activedescendant="copy move">x</div>
<div aria-activedescendant=" copy">x</div>
<div aria-activedescendant="copy  move">x</div>
<div aria-activedescendant="additions text">x</div>
<div aria-activedescendant="inline">x</div>
<div aria-activedescendant="x y">x</div>
<div aria-activedescendant="ﬃ">x</div>
<div aria-activedescendant="İnline">x</div>
<div aria-activedescendant="linK">x</div>
<div aria-activedescendant>x</div>
<div aria-activedescendant={x}>x</div>
