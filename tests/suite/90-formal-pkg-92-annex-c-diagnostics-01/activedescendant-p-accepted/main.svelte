<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<p aria-activedescendant="a" tabindex="0">x</p>
<p aria-activedescendant="a" tabindex={x}>x</p>
<p aria-activedescendant="a" {...rest}>x</p>
