<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-grabbed="">x</div>
<div aria-grabbed=" ">x</div>
<div aria-grabbed="	">x</div>
<div aria-grabbed=" ">x</div>
<div aria-grabbed="mixed">x</div>
<div aria-grabbed="True">x</div>
<div aria-grabbed="FALSE">x</div>
<div aria-grabbed="Mixed">x</div>
<div aria-grabbed="true ">x</div>
<div aria-grabbed=" true">x</div>
<div aria-grabbed="0">x</div>
<div aria-grabbed="1">x</div>
<div aria-grabbed="undefined">x</div>
<div aria-grabbed="null">x</div>
<div aria-grabbed="a b">x</div>
<div aria-grabbed>x</div>
<div aria-grabbed=''>x</div>
<div ARIA-GRABBED="nope">x</div>
