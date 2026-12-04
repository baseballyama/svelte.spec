<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<p class="c">t</p>{#if off}<div><Child><section class="c">t</section>tt<b slot="x">t</b></Child><Child><b slot="x">t</b>t</Child></div>{:else}<p>t</p>{#if on}{#each [1] as _}<section class="c">t</section>t{:else}t{/each}<section class="a">t</section>{:else}<section class="c">t</section>{/if}{/if}<span>t</span><p>t</p><i class="probe"></i>

<style>
	p + b ~ span {
		border-top-style: dotted;
	}
	.c + p + b {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
