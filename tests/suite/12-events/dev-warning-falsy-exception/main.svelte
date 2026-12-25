<script>
	const fail = (x) => {
		throw x;
	};
	const o = {
		get h() {
			throw 0;
		}
	};
</script>

<p onping={fail(0)}></p>
<i onping={o.h}></i>
