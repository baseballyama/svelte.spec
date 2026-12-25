<p>x</p>

<style>
	p:is(:global(.a)) { }
	p:is(:global(.a) :global) { }
	p:is(.x:global) { }
	p::slotted(:global) { }
</style>
