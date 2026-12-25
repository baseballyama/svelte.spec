<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-relevant="text">x</div>
<div aria-relevant="additions text">x</div>
<div aria-relevant="additions text">x</div>
<div aria-relevant="all removals">x</div>
<div aria-relevant="additions">x</div>
<div aria-relevant="all">x</div>
<div aria-relevant="removals">x</div>
<div aria-relevant={''}>x</div>
<div aria-relevant="{x}">x</div>
