<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#key on}{#each [] as _}<b>t</b>{:else}<div class="b c"><em>t</em><em class="b a">t</em><span class="a" id="x">t</span></div>{/each}{/key}<i class="probe"></i>

<style>
	#y, .a + b#x {
		border-top-style: dotted;
	}
	#x > em, #y div#x {
		border-right-style: dotted;
	}
	.a {
		border-bottom-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
