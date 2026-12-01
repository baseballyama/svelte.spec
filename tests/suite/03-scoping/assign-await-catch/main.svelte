{#await Promise.resolve(1) catch e}
	<button onclick={() => (e = 2)}>x</button>
{/await}
