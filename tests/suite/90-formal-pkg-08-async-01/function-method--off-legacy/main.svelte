<script>
	const p = Promise.resolve(1);
	const o = {
		async m() {
			await p;
		}
	};
	o.m();
</script>

<p>x</p>
