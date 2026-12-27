<p style:color="red"><b>x</b></p>
<q style="top: 0">x</q>

<style>
	b[style] { color: red }
	q[style*="color"] { color: red }
	p[style].z { color: red }
	[style="z"] > i { color: red }
	p[color] { color: red }
	p[styles] { color: red }
	p[class] { color: red }
	p > b[style*="color"] { color: red }
	p:is(b[style], p) { color: red }
	b[style="z"] { & { color: red } }
	p:has([style]) { color: red }
	q:is(:has([style])) { color: red }
</style>
