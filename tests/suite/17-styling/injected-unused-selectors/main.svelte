<svelte:options css="injected" />

<div class="foo">foo</div>

<style>
	.foo { color: green; }
	.unused { color: red; }
	.unused { .nested-unused { color: red; } }
	.unused:has(.unused) { color: red; }
	.foo, .unused { background-color: green; }
	.unused /* a, b */, .foo { font-weight: bold; }
	.unused, /* a, b */ .foo { font-style: italic; }
</style>
