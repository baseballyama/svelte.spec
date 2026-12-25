<p>x</p>

<style>
	:global(a, b) { }
	p:is(:global(a, b)) { }
	.x, :global(a, b), .y { }
	:global(a:is(b, c)) .x { }
</style>
