<script>
	let a = 1;
	let b = $state(2);
	let { c } = { c: 1 };
	var d;
	let e = $state.raw(3);
	export { a, b as x, c, d };
	export { e, a as y };
</script>

<p>text</p>
