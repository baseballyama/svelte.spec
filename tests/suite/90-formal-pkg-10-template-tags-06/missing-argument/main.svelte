<script>
	const probe = (v) => () => {
		console.log('+' + v);
		return () => console.log('-' + v);
	};
</script>

{#snippet s(a, b, c)}<i>{a}|{b}|{c}|{a === undefined}{b === undefined}{c === undefined}</i>{/snippet}
{@render s()}{@render s(1)}{@render s(1, 2)}{@render s(1, 2, 3)}{@render s(1, 2, 3, 4)}{@render s(undefined, null, 0)}
