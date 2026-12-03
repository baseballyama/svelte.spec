<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

{#if on}<div class="c"><span>t</span><Child><section class="c">t</section><b slot="x">t</b></Child></div><div><p>t</p>{#if off}<span>t</span><i class="c">t</i>{/if}</div>{:else}<section class="c"><div>t</div><section class="c"><section>t</section><section>t</section></section><section>t</section></section>{#if off}{#each [1,2] as _}t<div class="c">t</div>{/each}{#each [1,2] as _}tt{/each}{/if}{/if}<p class="a">t</p><section><Child><i class="a">t</i><section>t</section><section>t<p class="c">t</p><div>t</div></section><b slot="x">t</b></Child><Child>t<b slot="x">t</b></Child></section><i class="probe"></i>

<style>
	:root section ~ .c {
		border-top-style: dotted;
	}
	:global(body) section + section {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
