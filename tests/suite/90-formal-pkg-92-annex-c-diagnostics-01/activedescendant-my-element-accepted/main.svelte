<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<my-element aria-activedescendant="a" tabindex="0">x</my-element>
<my-element aria-activedescendant="a" tabindex={x}>x</my-element>
<my-element aria-activedescendant="a" {...rest}>x</my-element>
