<svelte:options customElement={{ tag: 'ce-ff-sl-000' }} />

<b>{Object.keys($$slots).filter((k) => $$slots[k]).sort().join(',')}</b><slot />
