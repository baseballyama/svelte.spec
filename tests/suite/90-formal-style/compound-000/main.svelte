<script>
	let on = $state(true);
	let off = $state(false);
</script>

<em data-x="one two">t</em><span class="b"><span class="a">t</span></span><i class="probe"></i>

<style>
	[data-x$="v"] {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
