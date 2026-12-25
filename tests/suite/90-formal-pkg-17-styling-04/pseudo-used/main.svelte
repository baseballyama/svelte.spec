<p class="a">x</p>

<style>
	:hover { color: red; }
	p:hover { color: red; }
	.a:focus:not-a-known-one { color: red; }
	:first-child.a { color: red; }
	p:nth-child(2n + 1) { color: red; }
	p:nth-child(2n of .z) { color: red; }
	p:dir(rtl) { color: red; }
	p:lang(en, fr) { color: red; }
	p:host-context(.z) { color: red; }
	p::before { color: red; }
	::selection { color: red; }
	p::slotted(.z) { color: red; }
	.a:hover::after { color: red; }
</style>
