<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#if off}<p><span class="b c">t</span><b>t</b><em class="a">t</em></p>{#if on}<div class="b">t</div><section id="x">t</section>{/if}{/if}<i class="probe"></i>

<style>
	#x {
		border-top-style: dotted;
	}
	.c ~ #x, * {
		border-right-style: dotted;
	}
	#y ~ .b {
		border-bottom-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
