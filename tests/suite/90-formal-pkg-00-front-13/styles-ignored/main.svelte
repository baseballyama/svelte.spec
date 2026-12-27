<h1>a</h1>
<p>b</p>
<!-- svelte-ignore css_unused_selector, foo -->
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
