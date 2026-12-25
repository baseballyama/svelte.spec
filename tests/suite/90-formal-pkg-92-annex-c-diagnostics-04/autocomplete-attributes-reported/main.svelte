<script>
	let { x, tag, rest, Comp } = $props();
	let v = $state();
	function f() {}
</script>

<input type="text" autocomplete>
<input type="text" autocomplete=bogus>
<input type='text' autocomplete='bogus'>
<input type autocomplete="bogus">
<input type="" autocomplete="bogus">
<input type={x} autocomplete="bogus">
<input type="{x}" autocomplete="bogus">
<input type="hidden" autocomplete="bogus">
<input type="checkbox" autocomplete="bogus">
<input type="text" autocomplete="bogus" {...rest}>
<input {...rest} type="text" autocomplete>
<input type="text" autocomplete="bogus" aria-hidden="true">
<input type="text" autocomplete="bogus" disabled>
