<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-hidden="">x</div>
<div aria-hidden=" ">x</div>
<div aria-hidden="	">x</div>
<div aria-hidden=" ">x</div>
<div aria-hidden="mixed">x</div>
<div aria-hidden="True">x</div>
<div aria-hidden="FALSE">x</div>
<div aria-hidden="Mixed">x</div>
<div aria-hidden="true ">x</div>
<div aria-hidden=" true">x</div>
<div aria-hidden="0">x</div>
<div aria-hidden="1">x</div>
<div aria-hidden="undefined">x</div>
<div aria-hidden="null">x</div>
<div aria-hidden="a b">x</div>
<div aria-hidden>x</div>
<div aria-hidden=''>x</div>
<div ARIA-HIDDEN="nope">x</div>
