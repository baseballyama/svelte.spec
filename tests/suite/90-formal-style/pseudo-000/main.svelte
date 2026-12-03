<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#if on}<div class="c"><section>t</section><div class="c">t</div></div>{:else}<span><em class="b">t</em><span class="a">t</span></span><b>t</b>{/if}<span>t</span><i class="probe"></i>

<style>
	*:has(> .b, p) {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
