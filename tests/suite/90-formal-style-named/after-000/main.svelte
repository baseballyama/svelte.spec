<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child><b slot="x">t</b><span class="a">t</span><section class="a"><section>t</section><i class="c">t</i><section><section>t</section><div>t</div><i>t</i></section></section><span class="a">t</span></Child>{#if off}<p>t</p>{#if off}<i>t</i><div class="a"><div class="c">t</div>tt</div>{:else}<div class="c">t<p>t</p>t</div>{#if off}t{:else}tt{/if}{/if}{:else}{#each [1,2] as _}<div><section>t</section>t</div>{/each}<div class="c"><Child><b slot="x">t</b>t</Child><Child><b slot="x">t</b><section>t</section>t</Child>t</div>{/if}<i class="probe"></i>

<style>
	section + div + i {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
