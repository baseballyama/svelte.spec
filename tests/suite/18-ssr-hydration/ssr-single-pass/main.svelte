<script>
	const counter = { n: 0 };
	function bump() {
		counter.n += 1;
		return '';
	}
</script>

<p>{counter.n}</p>
{bump()}
<p>{counter.n}</p>
