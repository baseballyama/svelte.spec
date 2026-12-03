<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<div><Child><b slot="x">t</b><div>t</div></Child><section><span>t</span><Child><b slot="x">t</b><div>t</div><p>t</p>t</Child><Child><div class="a">t</div><b slot="x">t</b></Child></section></div><div class="a"><i>t</i><div><Child><b slot="x">t</b><section>t</section></Child><i class="a">t</i><p>t</p></div>{#each [] as _}<i>t</i><section class="c"><span>t</span>t</section>{:else}{#each [1,2] as _}<i>t</i>t{/each}{/each}</div><Child><b slot="x">t</b><section class="c">t</section><i class="c">t</i>{#each [1,2] as _}<span>t</span>{#each [1,2] as _}<section class="a">t</section><i class="c">t</i>{/each}{/each}</Child><i class="probe"></i>

<style>
	div ~ i {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
