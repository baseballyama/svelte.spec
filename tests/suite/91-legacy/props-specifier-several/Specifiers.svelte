<script>
	let a;
	export { a as c };
	export { a, a as b };
</script>

<p>{a} {JSON.stringify($$restProps)}</p>
