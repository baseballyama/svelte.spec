{#await Promise.resolve(1) then v}
	<button onclick={() => (v = 2)}>x</button>
{/await}
