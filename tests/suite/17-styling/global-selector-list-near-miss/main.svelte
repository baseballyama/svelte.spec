<div><h1>x</h1><h2>y</h2></div>

<style>
	div, :global(h1, h2, h3) { color: red; }
	div :global(:is(h1, h2)) { color: red; }
	div :global(h1 ~ :is(h2, h3)) { color: red; }
</style>
