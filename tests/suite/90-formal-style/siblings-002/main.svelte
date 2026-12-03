<script>
	let on = $state(true);
	let off = $state(false);
</script>

<p>{#key on}<em>t</em><span class="b c">t</span>{/key}{#if on}<b id="x">t</b>{/if}</p><div>{#key on}<section>t</section><p>t</p>{/key}<p><b class="a">t</b><em>t</em></p><span><em>t</em><b>t</b><span class="b" id="x">t</span></span></div><i class="probe"></i>

<style>
	span#y {
		border-top-style: dotted;
	}
	.a {
		border-right-style: dotted;
	}
	#y, .a {
		border-bottom-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
