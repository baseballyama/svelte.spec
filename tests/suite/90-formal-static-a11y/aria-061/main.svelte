<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<input aria-hidden="false">
<input aria-hidden>
<input aria-activedescendant="a">
<input aria-activedescendant="a" tabindex="-1">
<input aria-activedescendant="a" {...x}>
<input aria-labeledby="a">
