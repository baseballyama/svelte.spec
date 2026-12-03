<svelte:options customElement={{ tag: 'ce-ff-sl-006', shadow: 'none' }} />

<b>{Object.keys($$slots).filter((k) => $$slots[k]).sort().join(',')}</b><slot name="b">fb</slot>
