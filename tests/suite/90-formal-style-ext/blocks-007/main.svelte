<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#if on}<span class="a">t</span>{:else}{#if on}<div><b>t</b>t<p class="b">t</p></div>{/if}<p>t</p>{/if}{#if off}<div class="a"><section>t</section>{#if on}t{:else}t{/if}{#if off}tt{:else}<b>t</b>{/if}</div>{/if}{#key on}<b>t</b><p class="b">t</p>{/key}{#each [1] as _}<section class="a">t</section>{/each}<i class="probe"></i>

<style>
	span + b + p {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
