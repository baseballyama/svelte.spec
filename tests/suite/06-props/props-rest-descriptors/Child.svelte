<script>
	let { a, ...rest } = $props();

	const d = Object.getOwnPropertyDescriptor(rest, 'b');
	const hidden = Object.getOwnPropertyDescriptor(rest, 'a');
	const missing = Object.getOwnPropertyDescriptor(rest, 'zz');
	const copy = { ...rest };
</script>

<p>{d.value} {d.enumerable} {d.configurable} {hidden === undefined} {missing === undefined}</p>
<p>{JSON.stringify(copy)} {Object.keys(rest).join(',')} {rest.zz === undefined} {'zz' in rest}</p>
