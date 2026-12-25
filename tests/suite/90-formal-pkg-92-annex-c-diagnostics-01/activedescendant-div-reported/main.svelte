<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-activedescendant="a">x</div>
<div aria-activedescendant={x}>x</div>
<div ARIA-ACTIVEDESCENDANT="a">x</div>
<div aria-activedescendant="a" TABINDEX="0">x</div>
<div aria-activedescendant="a" onclick={f} onkeydown={f}>x</div>
