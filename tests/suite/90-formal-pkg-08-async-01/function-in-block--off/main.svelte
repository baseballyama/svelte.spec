<script>
	const p = Promise.resolve(1);
	if (p) {
		const f = async () => {
			for await (const x of [p]) await x;
		};
		f();
	}
</script>

<p>x</p>
