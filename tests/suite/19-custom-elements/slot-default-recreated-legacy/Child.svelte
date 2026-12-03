<svelte:options customElement="ce-t-slot-recreated-legacy" />

<p>{Object.keys($$slots).filter((k) => $$slots[k]).sort().join(',')}</p>
<slot />
