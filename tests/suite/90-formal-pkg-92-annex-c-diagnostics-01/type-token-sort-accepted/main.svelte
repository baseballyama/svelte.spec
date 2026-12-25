<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-sort="none">x</div>
<div aria-sort="None">x</div>
<div aria-sort="other">x</div>
<div aria-sort="ascending">x</div>
<div aria-sort="descending">x</div>
<div aria-sort={''}>x</div>
<div aria-sort="{x}">x</div>
