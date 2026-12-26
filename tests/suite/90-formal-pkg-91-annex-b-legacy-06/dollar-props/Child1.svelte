<script>
	export let a;
	const t = () => {
		console.log('T', 1);
		return '';
	};
	$: console.log(1, $$props.b);
	$: console.log(2, $$restProps.b + ($$restProps.k + $$props.z));
	$: console.log(3, a);
	$: console.log(4, $$props.a);
	$: if ($$props.c) {
		console.log(5, 0);
	}
</script>

<p>{t()}</p>
<i>{$$props.a}</i>
<i>{$$props.b}</i>
<i>{$$restProps.c}</i>
<i>{$$restProps.a}</i>
