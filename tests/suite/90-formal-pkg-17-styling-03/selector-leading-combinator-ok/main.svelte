<p>x</p>

<style>
	p { > q { } @media print { + q { } } }
	p:has(> q, + q) { }
	p::slotted(> q) { }
</style>
