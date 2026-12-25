<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-orientation="undefined">x</div>
<div aria-orientation="horizontal">x</div>
<div aria-orientation="HORIZONTAL">x</div>
<div aria-orientation="vertical">x</div>
<div aria-orientation={''}>x</div>
<div aria-orientation="{x}">x</div>
