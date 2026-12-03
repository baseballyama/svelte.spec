<p>t</p>

<style>
	:root:is(.a) p { color: red; }
	:host:is(.b) p { color: red; }
	:root:is(.c, .d) { color: red; }
	p :global:is(.e) span { color: red; }
	p :global:is(:is(.f)) span { color: red; }
</style>
