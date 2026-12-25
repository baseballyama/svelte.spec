<script>
	let v = $state(0);
	v = 1;
	v += 1;
	v ??= 1;
	v++;
	--v;
	export { v };
</script>
