{#snippet  show ( a, { b, c: [d] = [4] } = { b: 2 }, [e, ...f] = [5, 6, 7], ) }
	<p>{a} {b} {d} {e} {f.join('+')}</p>
{/snippet  }

{@render show(1)}
{@render show(1, { b: 3, c: [8] }, [9])}
