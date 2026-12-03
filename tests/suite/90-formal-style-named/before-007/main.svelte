<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<section><span class="a">t</span><div><div class="a">t</div></div><Child><p>t</p>t<b slot="x">t</b><p>t</p></Child></section><span class="c">t</span>t{#if off}<section class="a">t</section>{#if off}<p>t</p><i class="a">t</i>{:else}{#each [1,2] as _}<section>t</section><span>t</span>{/each}<section class="c"><p>t</p></section>{/if}{/if}<i class="probe"></i>

<style>
	span + div + b {
		border-top-style: dotted;
	}
	.a + div {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
