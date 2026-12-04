<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

{#each [1,2] as _}<div>t</div><span>t</span>{/each}<Child><b slot="x">t</b><div class="a"><Child><b slot="x">t</b>t</Child>t</div><div><i>t</i><section>t<span>t</span></section><Child><b slot="x">t</b><p>t</p></Child></div>{#if on}{#each [1,2] as _}<i>t</i><div>t</div>{/each}{#each [1] as _}<div>t</div>{/each}{/if}</Child><section><Child>t<div><section>t</section><span>t</span>t</div><b slot="x">t</b></Child><div class="c">t</div><Child>{#if off}<section>t</section>{:else}<i>t</i>{/if}<span class="c">t</span><b slot="x">t</b></Child></section><i>t</i><i class="probe"></i>

<style>
	i + .c + b {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
