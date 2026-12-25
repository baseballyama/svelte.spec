<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-selected="">x</div>
<div aria-selected=" ">x</div>
<div aria-selected="	">x</div>
<div aria-selected=" ">x</div>
<div aria-selected="mixed">x</div>
<div aria-selected="True">x</div>
<div aria-selected="FALSE">x</div>
<div aria-selected="Mixed">x</div>
<div aria-selected="true ">x</div>
<div aria-selected=" true">x</div>
<div aria-selected="0">x</div>
<div aria-selected="1">x</div>
<div aria-selected="undefined">x</div>
<div aria-selected="null">x</div>
<div aria-selected="a b">x</div>
<div aria-selected>x</div>
<div aria-selected=''>x</div>
<div ARIA-SELECTED="nope">x</div>
