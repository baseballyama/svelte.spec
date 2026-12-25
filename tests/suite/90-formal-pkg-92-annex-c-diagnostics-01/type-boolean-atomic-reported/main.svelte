<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-atomic="">x</div>
<div aria-atomic=" ">x</div>
<div aria-atomic="	">x</div>
<div aria-atomic=" ">x</div>
<div aria-atomic="mixed">x</div>
<div aria-atomic="True">x</div>
<div aria-atomic="FALSE">x</div>
<div aria-atomic="Mixed">x</div>
<div aria-atomic="true ">x</div>
<div aria-atomic=" true">x</div>
<div aria-atomic="0">x</div>
<div aria-atomic="1">x</div>
<div aria-atomic="undefined">x</div>
<div aria-atomic="null">x</div>
<div aria-atomic="a b">x</div>
<div aria-atomic>x</div>
<div aria-atomic=''>x</div>
<div ARIA-ATOMIC="nope">x</div>
