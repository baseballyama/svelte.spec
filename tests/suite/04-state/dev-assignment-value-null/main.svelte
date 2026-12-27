<script>
	const holder = {
		get x() {
			return null;
		},
		set x(v) {}
	};
	console.log(typeof (holder.x = {}));
</script>
