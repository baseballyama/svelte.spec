<script>
	let on = $state(true);
	let off = $state(false);
</script>

<b class="a c">{#key on}<span class="a">t</span>{/key}{#key on}<span class="c">t</span><span class="b">t</span>{/key}</b><div id="y"><em class="b"><em class="b c">t</em><b id="y">t</b></em></div><i class="probe"></i>

<style>
	.b :global(.a) {
		border-top-style: dotted;
	}
	.b :global(.b) {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
