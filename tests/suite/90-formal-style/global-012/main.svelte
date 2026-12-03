<script>
	let on = $state(true);
	let off = $state(false);
</script>

<b><em id="y"><b class="b">t</b><span>t</span></em><span class="b"><span class="a b">t</span><span>t</span><span class="c" id="x">t</span></span>{#each [1] as _}<span id="y">t</span>{/each}</b><i class="probe"></i>

<style>
	span :global b {
		border-top-style: dotted;
	}
	span :global(.c) {
		border-right-style: dotted;
	}
	section :global .c {
		border-bottom-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
