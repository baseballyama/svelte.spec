{#snippet s({ a, ...others }, [x, ...xs])}
	<p>{a} {Object.keys(others).join(',')} {x} {xs.length}</p>
{/snippet}

{@render s({ a: 1, b: 2, c: 3 }, [1, 2, 3])}
