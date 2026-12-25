<script>
	let { x, tag, rest, Comp } = $props();
	let v = $state();
	function f() {}
</script>

<label>x</label>
<label FOR="i">x</label>
<label data-for="i">x</label>
<label aria-label="l">x</label>
<label aria-hidden="true">x</label>
<label id="i">x</label>
<label {@attach f}>x</label>
