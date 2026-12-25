<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-busy="">x</div>
<div aria-busy=" ">x</div>
<div aria-busy="	">x</div>
<div aria-busy=" ">x</div>
<div aria-busy="mixed">x</div>
<div aria-busy="True">x</div>
<div aria-busy="FALSE">x</div>
<div aria-busy="Mixed">x</div>
<div aria-busy="true ">x</div>
<div aria-busy=" true">x</div>
<div aria-busy="0">x</div>
<div aria-busy="1">x</div>
<div aria-busy="undefined">x</div>
<div aria-busy="null">x</div>
<div aria-busy="a b">x</div>
<div aria-busy>x</div>
<div aria-busy=''>x</div>
<div ARIA-BUSY="nope">x</div>
