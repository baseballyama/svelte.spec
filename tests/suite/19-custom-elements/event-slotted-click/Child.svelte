<svelte:options customElement="ce-t-slotted-click" />

<button onclick={() => $host().callback()}>
	<slot></slot>
</button>
