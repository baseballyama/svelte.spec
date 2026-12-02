<p class="foo">child</p>

<style>
	:global(div) > p { color: red; }
	:global(div) > :global(section) > p { color: blue; }
	:global(div) .foo { font-weight: bold; }
</style>
