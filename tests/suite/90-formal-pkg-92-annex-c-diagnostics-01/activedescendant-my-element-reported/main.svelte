<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<my-element aria-activedescendant="a">x</my-element>
<my-element aria-activedescendant={x}>x</my-element>
<my-element ARIA-ACTIVEDESCENDANT="a">x</my-element>
<my-element aria-activedescendant="a" TABINDEX="0">x</my-element>
<my-element aria-activedescendant="a" onclick={f} onkeydown={f}>x</my-element>
