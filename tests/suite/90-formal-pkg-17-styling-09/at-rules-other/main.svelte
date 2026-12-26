<script>
	import C0 from './C0.svelte';
	import C1 from './C1.svelte';
</script>

<div class="x"><p class="a"><b></b></p><C0 />{@html "<b></b>"}</div>
<p><b></b></p>
<C1 />

<style>
	@import url("other.css") layer(zero) print;
	@namespace svg url("http://www.w3.org/2000/svg");
	@layer three, one;
	@layer two;
	@font-face { font-family: MyFont; src: url("a.woff"); }
	@layer one { p { z-index: 1; } }
	@page :first { margin: 1cm; }
	@page :left { @top-left { content: "a"; } }
	@property --size { syntax: "*"; inherits: false; }
	@starting-style { p { z-index: 2; } .u { z-index: 3; } }
	@counter-style thumbs { symbols: "a"; system: cyclic; }
	@layer three.sub, two.sub;
	@font-face { font-family: Other; src: url("b.woff"); }
	@media all { @starting-style { .x p { z-index: 4; } } @layer four; @font-face { font-family: Third; } }
	p { z-index: 5; }
</style>
