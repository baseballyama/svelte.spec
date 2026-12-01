<svelte:options customElement="ce-t-event-dom" />

<button onclick={() => $host().dispatchEvent(new CustomEvent('ping', { detail: 1 }))}>go</button>
