<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-activedescendant="a" tabindex="0">x</div>
<div aria-activedescendant="a" tabindex={x}>x</div>
<div aria-activedescendant="a" {...rest}>x</div>
