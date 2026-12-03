<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#if off}{#each [] as _}<section class="b">t</section>{:else}<div class="b">t</div>{/each}<div><p class="b">t</p><span>t</span></div>{/if}{#if on}<div class="a"><b>t</b><div class="b"><div class="a">t</div>t</div><div class="b">t</div></div>t{:else}{#key on}{#if off}<section class="a">t</section>t{/if}<svelte:element this={'b'} class="a">t</svelte:element>{/key}{/if}<div class="a">t</div><i class="probe"></i>

<style>
	b ~ div {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
