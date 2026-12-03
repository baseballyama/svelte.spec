<script>
	let on = $state(true);
	let off = $state(false);
</script>

<div class="c a">{#each [] as _}<span class="c">t</span>{:else}<em class="b a">t</em>{/each}{#if off}<em>t</em>{/if}</div><b>t</b>{#key on}<section><section>t</section><em class="c">t</em><section class="b" id="x">t</section></section><span><span class="b a">t</span></span>{/key}<i class="probe"></i>

<style>
	#y :global span#y {
		border-top-style: dotted;
	}
	:global(.c) + em ~ p {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
