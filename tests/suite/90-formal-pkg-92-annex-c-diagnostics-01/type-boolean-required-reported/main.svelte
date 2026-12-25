<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-required="">x</div>
<div aria-required=" ">x</div>
<div aria-required="	">x</div>
<div aria-required=" ">x</div>
<div aria-required="mixed">x</div>
<div aria-required="True">x</div>
<div aria-required="FALSE">x</div>
<div aria-required="Mixed">x</div>
<div aria-required="true ">x</div>
<div aria-required=" true">x</div>
<div aria-required="0">x</div>
<div aria-required="1">x</div>
<div aria-required="undefined">x</div>
<div aria-required="null">x</div>
<div aria-required="a b">x</div>
<div aria-required>x</div>
<div aria-required=''>x</div>
<div ARIA-REQUIRED="nope">x</div>
