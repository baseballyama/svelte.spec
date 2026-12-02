<div>div</div>
<span class="x">span</span>
<p class="foo">p</p>

<style>
	div:global(.blue) { color: blue; }
	span:global(.blue).x { color: blue; }
	span.x:global(.bg) { background-color: red; }
	.foo:global([data-state='checked']) { background-color: red; }
</style>
