<script>
	export let n;
	export let d;
	const t = () => {
		console.log('T', 1);
		return '';
	};
	$: console.log(1, $$restProps.b);
	$: console.log(2, $$restProps.c + $$restProps.n);
</script>

<p>{t()}</p>
<i>{$$restProps.b}</i>
