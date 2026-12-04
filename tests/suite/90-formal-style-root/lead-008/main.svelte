<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<div class="a"><Child><p slot="x">t</p>{#each [1,2] as _}<p class="a">t</p>t{:else}<p>t</p>{/each}<p>t</p>{#if on}t{/if}</Child><Child><b class="c" slot="x">t</b>{#each [1] as _}t<i>t</i>{:else}<div class="a">t</div>{/each}t</Child></div><p>t</p><i class="a">t</i><div class="a"><p class="a">t</p><Child><p class="c" slot="x">t</p>{#each [1,2] as _}t<i>t</i>{:else}t{/each}{#if on}t{:else}t<span class="a">t</span>{/if}</Child>t</div><i class="probe"></i>

<style>
	:root ~ p {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
