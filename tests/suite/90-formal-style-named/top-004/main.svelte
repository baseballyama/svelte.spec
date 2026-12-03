<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

t<section class="a"><Child><p>t</p>{#each [1,2] as _}t{:else}t{/each}<b slot="x">t</b></Child></section><section>t</section><Child><i>t</i><i>t</i>{#each [1,2] as _}<div><p>t</p><section>t</section></div>{:else}<div class="a">t</div>{/each}<b slot="x">t</b></Child><i class="probe"></i>

<style>
	.a + section {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
