<script>
	export let a;
	const f = ($$props) => $$props.a;
</script>

<p>{a} {f({ a: 'script' })} {(($$props) => $$props.a)({ a: 'template' })} {$$props.a}</p>
