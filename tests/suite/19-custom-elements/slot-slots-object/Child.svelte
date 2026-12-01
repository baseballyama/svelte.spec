<svelte:options customElement="ce-t-slot-slots-object" />

<p>{Object.keys($$slots).filter((k) => $$slots[k]).sort().join(',')}</p>
<slot /><slot name="a" /><slot name="b" />
