<h1>a</h1>
<p>b</p>
<style>
	p, q, .a {
		color: red;
	}

	h1 {
		.b & {
			color: red;
		}
	}

	p:is(p, i) u, h1:is(h1, b) {
		color: red;
	}
</style>
