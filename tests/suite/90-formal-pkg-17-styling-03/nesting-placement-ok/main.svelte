<p>x</p>

<style>
	:global(&) { }
	:global(&.x) div { }
	:global(&, .x) { }
	p { & { } .x & { } q:is(&) { } }
	div { @media screen { & { } } }
	p::slotted(&) { }
</style>
