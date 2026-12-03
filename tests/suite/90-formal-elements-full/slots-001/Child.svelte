<svelte:options customElement={{ tag: 'ce-ff-sl-001' }} />

<b>{Object.keys($$slots).filter((k) => $$slots[k]).sort().join(',')}</b><slot name="b" /><slot />
