<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-checked="">x</div>
<div aria-checked=" ">x</div>
<div aria-checked="	">x</div>
<div aria-checked=" ">x</div>
<div aria-checked="True">x</div>
<div aria-checked="FALSE">x</div>
<div aria-checked="Mixed">x</div>
<div aria-checked="true ">x</div>
<div aria-checked=" true">x</div>
<div aria-checked="0">x</div>
<div aria-checked="1">x</div>
<div aria-checked="undefined">x</div>
<div aria-checked="null">x</div>
<div aria-checked="a b">x</div>
<div aria-checked>x</div>
<div aria-checked=''>x</div>
<div ARIA-CHECKED="nope">x</div>
