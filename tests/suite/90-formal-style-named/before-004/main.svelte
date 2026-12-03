<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<span>t</span><Child>{#each [] as _}<p class="c">t</p>{#each [] as _}t{:else}t{/each}{/each}<b slot="x">t</b>{#each [1,2] as _}{#each [1,2] as _}<span class="c">t</span><section>t</section>{/each}<span>t</span>{/each}</Child><Child><span>t</span><b slot="x">t</b>{#if off}{#if on}t{:else}t<div>t</div>{/if}{:else}<p class="c">t</p><i>t</i>{/if}</Child><p class="a">t</p><i class="probe"></i>

<style>
	span ~ p {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
