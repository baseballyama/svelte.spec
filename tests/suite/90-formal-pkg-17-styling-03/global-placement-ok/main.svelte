<p>x</p>

<style>
	.a :global(.b) :global(.c) { }
	:global(.a) .b { }
	:global(.a) .b :global(.c) .d { }
	.a :global(.b).x .c { }
</style>
