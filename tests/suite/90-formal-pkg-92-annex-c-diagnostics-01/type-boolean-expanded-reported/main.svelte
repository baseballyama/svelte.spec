<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-expanded="">x</div>
<div aria-expanded=" ">x</div>
<div aria-expanded="	">x</div>
<div aria-expanded=" ">x</div>
<div aria-expanded="mixed">x</div>
<div aria-expanded="True">x</div>
<div aria-expanded="FALSE">x</div>
<div aria-expanded="Mixed">x</div>
<div aria-expanded="true ">x</div>
<div aria-expanded=" true">x</div>
<div aria-expanded="0">x</div>
<div aria-expanded="1">x</div>
<div aria-expanded="undefined">x</div>
<div aria-expanded="null">x</div>
<div aria-expanded="a b">x</div>
<div aria-expanded>x</div>
<div aria-expanded=''>x</div>
<div ARIA-EXPANDED="nope">x</div>
