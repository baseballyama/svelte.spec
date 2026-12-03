<script>
	let on = $state(true);
	let off = $state(false);
</script>

<p data-x="v-1"><b class="b" data-x="one two">t</b><span class="a" data-x="one two" id="y">t</span><span data-x="1">t</span></p><p><em class="c">t</em></p><i class="probe"></i>

<style>
	span.b, [hidden~="v-1"] {
		border-top-style: dotted;
	}
	section[data-x^="v"], span.c {
		border-right-style: dotted;
	}
	[data-x*="v"] {
		border-bottom-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
