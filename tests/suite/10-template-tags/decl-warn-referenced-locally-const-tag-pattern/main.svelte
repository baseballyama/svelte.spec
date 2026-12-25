{let v = $state.raw('a')}
{#if true}
	{@const { x = v } = {}}
	{@const { [v]: y } = {}}
	{x}{y}
{/if}
<button onclick={() => (v = 'b')}>{v}</button>
