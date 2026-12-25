<script>
	let { x, tag, rest, onclick } = $props();
	function f() {}
</script>

<a aria-disabled>x</a>
<a aria-disabled={x}>x</a>
<a aria-disabled="false">x</a>
<a aria-disabled="TRUE">x</a>
<a aria-disabled="">x</a>
<a ARIA-DISABLED="true">x</a>
<a {@attach f}>x</a>
<a title="t">x</a>
<a class="c">x</a>
<a onclick={f}>x</a>
<a role="link">x</a>
<a aria-hidden="true">x</a>
<a rel="r">x</a>
<a target="t">x</a>
<a disabled>x</a>
