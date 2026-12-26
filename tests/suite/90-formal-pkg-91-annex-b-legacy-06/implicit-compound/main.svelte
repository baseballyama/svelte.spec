<script>
	let a = 1;
	const t = () => {
		console.log('T', 0);
		return '';
	};
	$: x += 1;
	$: y += a;
	$: console.log(1, x);
</script>

<p>{t()}</p>
<i>{x}</i>
<i>{y}</i>
