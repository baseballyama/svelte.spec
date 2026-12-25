<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<ul aria-activedescendant="a" tabindex="0">x</ul>
<ul aria-activedescendant="a" tabindex={x}>x</ul>
<ul aria-activedescendant="a" {...rest}>x</ul>
