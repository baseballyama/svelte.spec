{#snippet s(a, { b } = { b: 'B' }, c = a + '!')}<p>{a}{b}{c}</p>{/snippet}

{@render s('x')}
{@render s('y', { b: 'z' }, 'w')}
