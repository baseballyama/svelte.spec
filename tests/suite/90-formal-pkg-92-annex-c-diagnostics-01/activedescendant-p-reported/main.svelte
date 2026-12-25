<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<p aria-activedescendant="a">x</p>
<p aria-activedescendant={x}>x</p>
<p ARIA-ACTIVEDESCENDANT="a">x</p>
<p aria-activedescendant="a" TABINDEX="0">x</p>
<p aria-activedescendant="a" onclick={f} onkeydown={f}>x</p>
