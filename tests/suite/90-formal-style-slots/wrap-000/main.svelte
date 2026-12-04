<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<p>t</p><p>t</p><Child>{#each [1,2] as _}{#each [] as _}t{/each}{:else}{#if on}t{/if}{/each}{#if off}{#each [1,2] as _}tt{/each}{:else}t{/if}{#if off}t{:else}{#each [1,2] as _}t{/each}<i class="c">t</i>{/if}<b slot="x">t</b></Child><i>t</i><i class="probe"></i>

<style>
	i ~ p + b {
		border-top-style: dotted;
	}
	.c + b {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
