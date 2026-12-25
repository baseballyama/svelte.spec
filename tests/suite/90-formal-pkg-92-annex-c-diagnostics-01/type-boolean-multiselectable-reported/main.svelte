<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-multiselectable="">x</div>
<div aria-multiselectable=" ">x</div>
<div aria-multiselectable="	">x</div>
<div aria-multiselectable=" ">x</div>
<div aria-multiselectable="mixed">x</div>
<div aria-multiselectable="True">x</div>
<div aria-multiselectable="FALSE">x</div>
<div aria-multiselectable="Mixed">x</div>
<div aria-multiselectable="true ">x</div>
<div aria-multiselectable=" true">x</div>
<div aria-multiselectable="0">x</div>
<div aria-multiselectable="1">x</div>
<div aria-multiselectable="undefined">x</div>
<div aria-multiselectable="null">x</div>
<div aria-multiselectable="a b">x</div>
<div aria-multiselectable>x</div>
<div aria-multiselectable=''>x</div>
<div ARIA-MULTISELECTABLE="nope">x</div>
