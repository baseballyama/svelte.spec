{#if true}
	{let v = $state.raw(1)}
	{@const n = $inspect(v)}
	<button onclick={() => (v = 2)}>{v}</button>
{/if}
