<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<div><Child>t<b slot="x">t</b></Child>{#each [1,2] as _}<span class="a">t</span>{/each}</div><Child><b slot="x">t</b><section><section>t</section>t</section><div class="a">t</div></Child><i class="probe"></i>

<style>
	:global(main) section ~ div + section {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
