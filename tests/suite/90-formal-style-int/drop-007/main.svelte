<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child><section><section class="a"><section>t</section>t</section><Child><span>t</span><b slot="x">t</b></Child><p class="a">t</p></section>{#each [] as _}<i class="a">t</i>{/each}<b slot="x">t</b></Child>t<p class="b">t</p><i class="probe"></i>

<style>
	.a + section ~ section {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
