<p class="a"><span>one</span></p>
<p><span>two</span></p>

<style>
	p {
		margin: 0;
	}
	p:is(#u, .a) :global {
		span {
			color: red;
		}
	}
</style>
