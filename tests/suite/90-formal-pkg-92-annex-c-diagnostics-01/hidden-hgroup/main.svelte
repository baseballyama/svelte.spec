<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<hgroup aria-hidden="true">x</hgroup>
<hgroup aria-hidden="false">x</hgroup>
<hgroup aria-hidden>x</hgroup>
<hgroup aria-hidden="">x</hgroup>
<hgroup aria-hidden={x}>x</hgroup>
<hgroup aria-hidden="a{x}">x</hgroup>
<hgroup ARIA-HIDDEN="true">x</hgroup>
<hgroup aria-hide={x}>x</hgroup>
<hgroup hidden>x</hgroup>
