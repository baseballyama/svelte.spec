<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<td aria-activedescendant="a">x</td>
<td aria-activedescendant={x}>x</td>
<td ARIA-ACTIVEDESCENDANT="a">x</td>
<td aria-activedescendant="a" tabindex="0">x</td>
<td aria-activedescendant="a" tabindex={x}>x</td>
<td aria-activedescendant="a" TABINDEX="0">x</td>
<td aria-activedescendant="a" {...rest}>x</td>
<td aria-activedescendant="a" onclick={f} onkeydown={f}>x</td>
