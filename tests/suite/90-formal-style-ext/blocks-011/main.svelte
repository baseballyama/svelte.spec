<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#each [1,2] as _}{#each [1] as _}{#if on}<b>t</b>{/if}<b class="b">t</b>{/each}<b>t</b>{/each}{#if off}<p class="b">t</p>{#if on}{#key on}<b>t</b>{/key}<p class="b">t</p>{/if}{:else}{#each [1,2] as _}{#each [] as _}<p class="a">t</p>{:else}<section>t</section>{/each}<b class="a">t</b>{:else}<span class="b">t</span>{/each}<section>t</section>{/if}<i class="probe"></i>

<style>
	section + b {
		border-top-style: dotted;
	}
	.a + b {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
