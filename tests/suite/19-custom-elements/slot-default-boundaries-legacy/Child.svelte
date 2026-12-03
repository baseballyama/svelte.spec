<svelte:options customElement="ce-t-slot-boundaries-legacy" />

<p>{Object.keys($$slots).filter((k) => $$slots[k]).sort().join(',')}</p>
<slot /><slot name="a" />
