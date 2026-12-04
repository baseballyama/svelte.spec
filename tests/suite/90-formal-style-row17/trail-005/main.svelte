<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#each [] as _}{#if on}<p class="a">t</p><span class="a">t</span>{:else}<div class="a">t</div>{#if off}<section>t</section><i>t</i>{:else}tt{/if}{/if}{/each}<div>t</div><i class="probe"></i>

<style>
	.c :root {
		border-top-style: dotted;
	}
	div ~ :root {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
