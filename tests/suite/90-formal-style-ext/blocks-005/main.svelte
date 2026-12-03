<script>
	let on = $state(true);
	let off = $state(false);
</script>

<p>t</p><b class="a">t</b><div class="b">{#each [1] as _}{#each [] as _}tt{:else}<span class="a">t</span>{/each}<section>t<b class="a">t</b><b class="b">t</b></section>{/each}{#if on}<p>t</p>{#each [] as _}<div>t</div>{:else}t{/each}{/if}</div>{#key on}<section>{#each [1] as _}<div>t</div>t{:else}<p class="a">t</p>{/each}<b>t</b></section><span>t</span>{/key}<i class="probe"></i>

<style>
	.a + section + p {
		border-top-style: dotted;
	}
	.a + section + p {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
