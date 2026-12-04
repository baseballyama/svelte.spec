<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<p class="a">t</p><Child>{#if on}<p class="a">t</p>{:else}<div class="c"><p class="a">t</p>tt</div>{#each [1,2] as _}t{/each}{/if}{#each [] as _}t{/each}<b slot="x">t</b></Child><Child>{#if on}<span class="c">t</span>{:else}{#if on}<div>t</div>t{:else}<div>t</div>t{/if}<div class="c">t</div>{/if}<b slot="x">t</b>{#each [] as _}{#each [1] as _}t{:else}<section class="c">t</section>{/each}{:else}{#each [1,2] as _}<div class="c">t</div>{:else}t{/each}{/each}</Child><div>{#each [] as _}{#each [] as _}t{/each}<p>t</p>{:else}<i class="a">t</i>{/each}</div><i class="probe"></i>

<style>
	p ~ b {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
