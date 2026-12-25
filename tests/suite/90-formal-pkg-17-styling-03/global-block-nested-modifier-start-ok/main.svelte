<p>x</p>

<style>
	div :global { &.x { } }
	div { :global { &.x { } } }
	:global { p { & .x { } } }
	:global .a { & .x { } }
	:global(.a) { &.x { } }
</style>
