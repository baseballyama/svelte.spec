<svelte:options customElement={{ tag: 'ce-ff-sl-007', shadow: 'none' }} />

<b>{Object.keys($$slots).filter((k) => $$slots[k]).sort().join(',')}</b><slot name="a" /><slot name="b">fb</slot><slot>fd</slot>
