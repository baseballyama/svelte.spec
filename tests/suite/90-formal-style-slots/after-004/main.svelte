<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child>{#if off}{#if on}t<i class="a">t</i>{/if}{:else}<div>t</div>{#if off}<div>t</div>{/if}{/if}<b slot="x">t</b>{#each [1,2] as _}{#each [1,2] as _}<i>t</i><div class="a">t</div>{:else}t{/each}<div class="a">t</div>{/each}</Child><section>t</section>t<span class="a">t</span><i class="probe"></i>

<style>
	b + section {
		border-top-style: dotted;
	}
	b + section {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
