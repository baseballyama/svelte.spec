<script>
	let on = $state(true);
	let off = $state(false);
</script>

<span class="a">t</span>{#each [1] as _}{#each [1,2] as _}<span class="c">t</span><div>tt</div>{:else}<p>t</p>{/each}{#each [1] as _}<i>t</i>{/each}{/each}{#each [1] as _}{#if on}{#each [] as _}<span>t</span><div class="a">t</div>{/each}{:else}{#each [1] as _}<div class="a">t</div>{/each}{#each [1,2] as _}t{:else}t{/each}{/if}{/each}<i class="probe"></i>

<style>
	:root > div {
		border-top-style: dotted;
	}
	:root .a {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
