{#if true}
	{let n = $state(0)}
	<div>{#snippet s()}<i>{n}</i>{/snippet}{@render s()}</div>
	<button onclick={() => (n += 1)}>{n}</button>
{/if}
