<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#each [] as _}<section class="b">t</section>{#each [1] as _}<section><b class="a">t</b><div>t</div>t</section>{/each}{/each}{#each [] as _}{#key on}<section class="b">t</section>{/key}<div class="b">t</div>{:else}{#each [1] as _}<span>t</span>t{:else}{#if off}<b class="a">t</b>t{:else}<div>t</div><section>t</section>{/if}{/each}{/each}{#key on}{#each [1] as _}t<span>t</span>{/each}{/key}{#key on}{#each [1] as _}<div class="a">t</div><b>t</b>{/each}{#if off}{#if off}<p>t</p>{/if}{:else}<span>t</span>t{/if}{/key}<i class="probe"></i>

<style>
	span + div + b {
		border-top-style: dotted;
	}
	span + span {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
