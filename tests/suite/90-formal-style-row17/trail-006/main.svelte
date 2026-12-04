<script>
	let on = $state(true);
	let off = $state(false);
</script>

<i>t</i>{#if on}tt{/if}{#each [] as _}{#if on}{#each [] as _}<p>t</p>t{/each}<div class="c">tt</div>{:else}t{#each [1,2] as _}<section class="a">t</section>t{/each}{/if}{/each}<i class="probe"></i>

<style>
	i > :root {
		border-top-style: dotted;
	}
	section ~ :root {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
