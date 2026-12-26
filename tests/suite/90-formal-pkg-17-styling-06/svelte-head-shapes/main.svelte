<svelte:head><link class="a"><meta class="b"></svelte:head>
<div><p class="a">x</p></div>
<h1 class="probe">x</h1>

<style>
	link { & + meta { border-top-style: dotted; } ~ p { border-right-style: dotted; } border-bottom-style: dotted; }
	.a { &:is(link) { border-left-style: dotted; } & + .b { float: left; } clear: both; }
	p:is(meta, .a) { position: relative; }
	link:has(+ meta) { table-layout: fixed; }
	div:has(~ link) { vertical-align: top; }
	.probe { outline-style: dotted; }
</style>
