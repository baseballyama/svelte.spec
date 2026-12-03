<script>
	let { x } = $props();
</script>

<a aria-activedescendant="i">x</a>
<div aria-activedescendant="i" tabindex={x}></div>
<div aria-activedescendant={x}></div>
<a href="/" aria-activedescendant="i">x</a>
