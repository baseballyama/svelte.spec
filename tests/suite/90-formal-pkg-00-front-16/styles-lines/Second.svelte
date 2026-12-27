<ul class="a"><li data-k="V">1</li><li>2</li><li class="b">3</li></ul><p>x <b>y</b></p>

<style
	>
	ul
	>
	li[
	data-k
	=
	"v"
	i
	] { color: red; }
	li:nth-child(
	2n
	+
	1
	) { margin-top: 1px; }
	li
	+
	li
	,
	p
	b { padding-top: 2px; }
	li:not(
	.b
	,
	.c
	) { letter-spacing: 3px; }
	li:is(
	.b
	)
	,
	p
	>
	u { word-spacing: 4px; }
</style
	>
