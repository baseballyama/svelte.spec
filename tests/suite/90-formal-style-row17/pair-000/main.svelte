<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

{#each [] as _}<section class="a"><span class="a">t</span>{#if on}t{/if}<Child><section class="c">t</section>t<b slot="x">t</b></Child></section><span class="c">t</span>{/each}<Child><i slot="x">t</i>{#each [1] as _}{#each [1] as _}<i class="a">t</i>{:else}t{/each}t{:else}<section class="c"><div class="a">t</div><div>t</div>t</section>{/each}</Child><i class="probe"></i>

<style>
	:root > .a {
		border-top-style: dotted;
	}
	:root > b {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
