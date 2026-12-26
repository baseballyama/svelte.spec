{#snippet object({ a = c, c })}<i>{c}</i><b title={typeof a}></b>{/snippet}
{#snippet array([a = c, c])}<i>{c}</i><b title={typeof a}></b>{/snippet}
{#snippet self(a = a)}<i>self</i><b title={typeof a}></b>{/snippet}

{@render object({ c: 1 })}
{@render array([undefined, 2])}
{@render self()}
