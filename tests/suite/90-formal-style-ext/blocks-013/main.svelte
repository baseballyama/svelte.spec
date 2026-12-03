<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#each [1,2] as _}{#each [1,2] as _}{#if on}t<div>t</div>{:else}<b class="a">t</b>t{/if}{/each}{/each}{#key on}{#each [1,2] as _}{#if off}<b>t</b>{:else}<section class="a">t</section><section>t</section>{/if}<span class="b">t</span>{/each}<span>t</span>{/key}{#key on}<span class="a">t</span>{#if on}<span>t</span><section class="a">t</section>{/if}{/key}{#each [1] as _}<p class="a">t</p><p class="a">t</p>{/each}<i class="probe"></i>

<style>
	.b ~ span + span {
		border-top-style: dotted;
	}
	section + section {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
