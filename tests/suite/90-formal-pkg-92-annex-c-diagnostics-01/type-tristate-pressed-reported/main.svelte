<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-pressed="">x</div>
<div aria-pressed=" ">x</div>
<div aria-pressed="	">x</div>
<div aria-pressed=" ">x</div>
<div aria-pressed="True">x</div>
<div aria-pressed="FALSE">x</div>
<div aria-pressed="Mixed">x</div>
<div aria-pressed="true ">x</div>
<div aria-pressed=" true">x</div>
<div aria-pressed="0">x</div>
<div aria-pressed="1">x</div>
<div aria-pressed="undefined">x</div>
<div aria-pressed="null">x</div>
<div aria-pressed="a b">x</div>
<div aria-pressed>x</div>
<div aria-pressed=''>x</div>
<div ARIA-PRESSED="nope">x</div>
