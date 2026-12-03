<div class="a"><p class="k one"><span class="x">has</span></p></div>
<p class="k c d two"><span class="b">not</span></p>

<style>
	p:has(.x) { color: red; }
	:global(p.k.one) { color: green; }
	p:not(.a .b) { font-style: italic; }
	:global(p.k.c.d) { font-style: normal; }
</style>
