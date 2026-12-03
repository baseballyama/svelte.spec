<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<section class="a">t</section><Child>{#each [] as _}<span>t</span>{:else}<i>t</i>{/each}<section>t</section><div class="b"><i>t</i><section class="b">t</section><div class="b">t</div></div><b slot="x">t</b></Child><span>t</span>{#each [1] as _}<div>t</div>{/each}<i class="probe"></i>

<style>
	i + section {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
