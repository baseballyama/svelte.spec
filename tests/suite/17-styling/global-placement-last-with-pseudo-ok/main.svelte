<div class="foo"><p class="bar">x</p></div>

<style>
	.foo :global(.bar)::after { color: red; }
	.foo :global(p):first-child { color: red; }
	.foo :global(.bar):first-child { color: red; }
</style>
