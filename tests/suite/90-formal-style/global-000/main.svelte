<script>
	let on = $state(true);
	let off = $state(false);
</script>

<em id="x"><span class="b">t</span></em><span class="c">{#if on}<span class="a">t</span>{/if}<b class="b c">t</b><em><span class="b">t</span><b class="a b" id="y">t</b></em></span><i class="probe"></i>

<style>
	section > b :global #x {
		border-top-style: dotted;
	}
	.b :global .c {
		border-right-style: dotted;
	}
	:global(.a) ~ #y > em, :global(.b) #x > .b {
		border-bottom-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
