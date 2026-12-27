<script>
	const on = 'x';
	const name = 'u';
</script>

<p style:margin="0"><b>x</b></p>
<q style="top: 0" style:--x|important={on}>x</q>
<u style:on>x</u>
<svelte:element this={name} style:color="red">x</svelte:element>

<style>
	[style] { color: red }
	[STYLE] { color: red }
	p[style="z"] { color: red }
	p[style*="color"] { color: red }
	p[style^='z' i] { color: red }
	p[style$="z" s] { color: red }
	p[style~="z"] { color: red }
	p[style|="z"] { color: red }
	p[style=""] { color: red }
	q[style="z"] { color: red }
	u[style*="z"] { color: red }
	a[style*="z"] { color: red }
	p[style*="z"] > b { color: red }
	[style="z"] + q { color: red }
	p:is([style="z"]) { color: red }
	q:not(.z)[style="z"] { color: red }
	p:has(+ [style="z"]) { color: red }
	p { &[style="z"] { color: red } }
	[style="z"] { & > b { color: red } }
	p:is(:has(+ [style="z"])) { color: red }
	[style="z"] { + [style="y"] { &:not(.z) { color: red } } }
</style>
