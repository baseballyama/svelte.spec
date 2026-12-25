<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-multiline="">x</div>
<div aria-multiline=" ">x</div>
<div aria-multiline="	">x</div>
<div aria-multiline=" ">x</div>
<div aria-multiline="mixed">x</div>
<div aria-multiline="True">x</div>
<div aria-multiline="FALSE">x</div>
<div aria-multiline="Mixed">x</div>
<div aria-multiline="true ">x</div>
<div aria-multiline=" true">x</div>
<div aria-multiline="0">x</div>
<div aria-multiline="1">x</div>
<div aria-multiline="undefined">x</div>
<div aria-multiline="null">x</div>
<div aria-multiline="a b">x</div>
<div aria-multiline>x</div>
<div aria-multiline=''>x</div>
<div ARIA-MULTILINE="nope">x</div>
