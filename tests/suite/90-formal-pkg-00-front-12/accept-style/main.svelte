<p class="a">b</p>

<style>
	@media (min-width: 1px) { .a:not(.b) > :global(.c) { color: red; &:hover { --x: a b; } } }
	:global { .d { color: red } }
	p:nth-child(2n + 1 of .a), :global(p) .a { background: url(data:image/png;base64,a}) }
	@keyframes -global-k { from { top: 0 } 50.5% { top: 1px } }
</style>
