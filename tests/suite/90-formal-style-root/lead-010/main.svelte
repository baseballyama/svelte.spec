<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#each [1] as _}<section>t</section><p class="c">t</p>{:else}{#if off}{#if on}t{/if}<p class="c">t</p>{:else}{#if off}<span>t</span>{:else}t<div>t</div>{/if}{/if}{/each}<i>t</i><i class="probe"></i>

<style>
	:root ~ i {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
