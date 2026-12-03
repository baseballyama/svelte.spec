<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

{#each [1,2] as _}t{:else}{#each [1,2] as _}{#if off}<div>t</div>t{:else}<i class="a">t</i>{/if}{#each [1,2] as _}<i>t</i><span class="a">t</span>{/each}{:else}<div><i class="a">t</i></div>{/each}{/each}<section class="b"><p class="a">t</p></section><Child>{#each [1,2] as _}t{:else}{#each [1] as _}<div>t</div>t{/each}{/each}<b slot="x">t</b></Child><i class="probe"></i>

<style>
	p ~ span {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
