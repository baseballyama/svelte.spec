<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-disabled="">x</div>
<div aria-disabled=" ">x</div>
<div aria-disabled="	">x</div>
<div aria-disabled=" ">x</div>
<div aria-disabled="mixed">x</div>
<div aria-disabled="True">x</div>
<div aria-disabled="FALSE">x</div>
<div aria-disabled="Mixed">x</div>
<div aria-disabled="true ">x</div>
<div aria-disabled=" true">x</div>
<div aria-disabled="0">x</div>
<div aria-disabled="1">x</div>
<div aria-disabled="undefined">x</div>
<div aria-disabled="null">x</div>
<div aria-disabled="a b">x</div>
<div aria-disabled>x</div>
<div aria-disabled=''>x</div>
<div ARIA-DISABLED="nope">x</div>
