<div class="plain">red</div>
<div class="foo">bold/pink</div>
<section>{@html '<p class="whatever">html</p>'}</section>
<div><p>styled</p></div>

<style>
	:global(div) { color: red; }
	:global(div.foo) { color: pink; }
	:global(.foo) { font-weight: bold; }
	section :global(.whatever) { color: green; }
	:global(.whatever) section { color: green; }
	p { background-color: red; }
</style>
