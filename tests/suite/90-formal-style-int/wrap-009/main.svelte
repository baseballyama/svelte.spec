<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child>{#if on}{#each [1] as _}t{/each}{#each [] as _}t{:else}t{/each}{:else}{#each [1] as _}<i>t</i>{/each}{/if}t{#each [1,2] as _}{#each [] as _}t{:else}<section class="b">t</section>{/each}t{/each}<b slot="x">t</b></Child><Child><p class="a">t</p>{#each [1,2] as _}<i>t</i><span>t</span>{/each}<b slot="x">t</b></Child>{#if off}<p>t</p><i>t</i>{:else}<section class="a"><div class="b">t</div><i>t</i>{#if off}tt{:else}t<section>t</section>{/if}</section>{/if}<Child>{#if off}<i class="b">t</i>{:else}{#each [] as _}tt{:else}t{/each}{#each [1] as _}tt{/each}{/if}<span>t</span>{#each [1] as _}{#each [1,2] as _}<i class="a">t</i>t{:else}t{/each}<section class="a">t</section>{/each}<b slot="x">t</b></Child><i class="probe"></i>

<style>
	i + .b ~ .a {
		border-top-style: dotted;
	}
	div + i + section {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
