<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#if on}<span>t</span>{:else}{#each [1,2] as _}<p class="a">t</p>{#if on}<div class="a">t</div>{/if}{/each}t{/if}{#each [1] as _}{#each [1] as _}<p>t</p>{/each}{/each}<i>t</i>{#each [] as _}{#if off}{#if on}t{/if}<i>t</i>{/if}<p>t</p>{/each}<i class="probe"></i>

<style>
	i {
		i {
			border-top-style: dotted;
		}
	}
	p {
		span {
			border-right-style: dotted;
		}
	}
	.probe {
		outline-style: dotted;
	}
</style>
