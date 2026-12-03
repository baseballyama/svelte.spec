<script>
	let on = $state(true);
	let off = $state(false);
</script>

<p class="a">{#each [1,2] as _}<span class="b">t</span><b class="b">t</b>{/each}<span><span>t</span></span><b>t</b></p><i class="probe"></i>

<style>
	:global(.c) + .a {
		border-top-style: dotted;
	}
	.a + b :global #x {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
