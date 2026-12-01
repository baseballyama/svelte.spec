<div class="a"><p id="b" data-x="y">x</p></div>
<style>
/* comment */
@charset "utf-8";
@import url("foo.css") screen;
@namespace svg url(http://www.w3.org/2000/svg);
@font-face { font-family: X; src: url(x.woff); }
@media (min-width: 1px) and (max-width: 9999px) { .a { color: red; } }
@supports (display: grid) { p { display: grid } }
@layer base, theme;
@layer base { #b { color: blue } }
@keyframes k { from { opacity: 0 } 50% { opacity: .5 } 100% { opacity: 1 } }
.a {
	color: red;
	p { color: blue; }
	&:hover { color: green }
	@media screen { & { color: black } }
}
p[data-x="y"], p[data-x='y' i], p[data-x], p[ data-x ^= y ] {}
p:nth-child(2n + 1 of .z), p:nth-of-type(odd), p:nth-last-child(-n+3), p:not(.c, .d) {}
*|p, p::before, p::after, .a > p, .a p, :global(.a ~ p), :global(.a + p) {}
.\61 > p {}
:global(svg|a) {}
</style>
