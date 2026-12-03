<script>
	let on = $state(true);
	let off = $state(false);
</script>

<p><b><b>t</b><b id="x">t</b><span>t</span></b><em class="c">t</em></p><i class="probe"></i>

<style>
	.a b:has(#x, div) {
		border-top-style: dotted;
	}
	#y:where(em > p#x, .a > .b) {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
