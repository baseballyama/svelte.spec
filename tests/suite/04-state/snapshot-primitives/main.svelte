<script>
	const values = [5, 'a', null, undefined, NaN, 10n, true, -0];
	const same = values.map((v) => Object.is($state.snapshot(v), v));
</script>

<p>{same.join(',')}</p>
