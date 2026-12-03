<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<div class="b">t</div><Child><section>{#if off}tt{/if}<Child>ttt<b slot="x">t</b></Child><section>t</section></section><section class="b"><Child>tt<div>t</div><b slot="x">t</b></Child><Child><section class="b">t</section><div>t</div>t<b slot="x">t</b></Child><div class="a">t</div></section><p class="a">t</p><b slot="x">t</b></Child><Child><div class="a"><p>t</p></div><b slot="x">t</b></Child>{#each [1,2] as _}<i>t</i>{:else}<section>t</section>{/each}<i class="probe"></i>

<style>
	.b + div {
		border-top-style: dotted;
	}
	div ~ section + p {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
