<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<p class="a">t</p><Child><i class="b">t</i><section class="b">t</section>{#each [1,2] as _}{#if off}t{:else}<span>t</span>{/if}<section class="a">t</section>{:else}{#if off}t{:else}<section class="a">t</section>t{/if}{/each}<b slot="x">t</b></Child><p class="a">t</p><p class="a">t</p><i class="probe"></i>

<style>
	.a + i {
		border-top-style: dotted;
	}
	i ~ span {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
