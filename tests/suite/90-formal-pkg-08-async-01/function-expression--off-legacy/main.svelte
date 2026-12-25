<script>
	const p = Promise.resolve(1);
	const f = async function () {
		return await p;
	};
	f();
</script>

<p>x</p>
