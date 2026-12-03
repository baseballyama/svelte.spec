<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#each [1,2] as _}<div>t</div>{#key on}<section class="a">t</section>{/key}{:else}{#if on}<em>t</em>{:else}<span class="c b" id="x">t</span>{/if}{/each}<i class="probe"></i>

<style>
	#y em:where(div.a > span, #y), section #y:where(section p) {
		border-top-style: dotted;
	}
	section:not(p b) {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
