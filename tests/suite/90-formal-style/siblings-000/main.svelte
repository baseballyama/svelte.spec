<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#each [1] as _}<p class="b"><span>t</span></p>{:else}{#each [] as _}<em>t</em><span class="a" id="x">t</span>{:else}<em>t</em>{/each}{/each}<section>t</section><i class="probe"></i>

<style>
	#x, .c {
		border-top-style: dotted;
	}
	b + span.c, #x {
		border-right-style: dotted;
	}
	span.a ~ #y {
		border-bottom-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
