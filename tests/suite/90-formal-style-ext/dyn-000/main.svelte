<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#key on}{#each [1,2] as _}{#key on}tt{/key}{#if off}<section>t</section>{:else}<b class="b">t</b>t{/if}{:else}<p class="a">t</p>{/each}<div class="a">t</div>{/key}t<svelte:element this={null} class="a"><section class="b">t</section>{#if on}t{#each [] as _}tt{/each}{/if}</svelte:element><i class="probe"></i>

<style>
	.b + b {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
