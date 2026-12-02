<script>
	let eid = 1;
	let foo;
	let bar;
	const list = [{ id: (eid = foo = 2) }];
	for (let i = (bar = 0); i < 3; i += 1) {
		bar += i;
	}
</script>

<p>{foo} {eid} {bar} {list[0].id}</p>
