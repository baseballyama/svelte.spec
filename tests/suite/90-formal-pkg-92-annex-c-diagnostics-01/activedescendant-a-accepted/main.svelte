<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<a aria-activedescendant="a" tabindex="0">x</a>
<a aria-activedescendant="a" tabindex={x}>x</a>
<a aria-activedescendant="a" {...rest}>x</a>
