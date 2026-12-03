<script>
	let on = $state(true);
	let off = $state(false);
</script>

<span>t</span>{#if off}{#each [1,2] as _}<div>t</div>{:else}<em class="b a">t</em>{/each}{#if on}<p class="c">t</p><div class="b">t</div>{:else}<section class="a">t</section><p class="a">t</p>{/if}{/if}<i class="probe"></i>

<style>
	.a:is(p) {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
